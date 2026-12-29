//! The client's Stateless Reset to the connection that the datagram's first bytes name (RFC 9000 §10.3.1): it names no other connection there, and no
//! key of the life makes an error of any packet of it, whatever their headers, and one of 1-RTT opens one only as a number that the life had taken under
//! those keys before (`own_errless`). Then the walk finds no error (no KEY_UPDATE_ERROR: the key phase's record is in order with that number in), and where the connection processes no packet of it the reset token at its end drains the connection, by `receive` where the table still
//! leads the ID there, by the token's route where it does not. Where no key opens any packet of it (`own_unread`) none is processed. `reset_out.rs`
//! has the datagram that names no connection. docs/areas/cl-recv.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::excused_run::*;
use crate::heard::*;
use crate::heard_out::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::received::lemma_lives_then;
use crate::reset_out::*;
use crate::path_link::{lemma_slot_paths, slot_path};
use crate::slot_paths::addrs_apart;
use crate::taken::lemma_added;
use crate::theorem::*;
use crate::token_lives::*;
use crate::token_table::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::opened::{packet_at, unprotected_at};
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use quictls::api_spec::qs_acts::{done_at, gone, was_got};
use quic::payload::PacketKind;
use quic::route::{find_key, ConnId, SpecRoute};
use quictls::api_spec::qs_acts::{key_is, largest_got};
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::SpecRand;
use crate::why_run::first_rx;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quictls::api_spec::qs_opens::{errless_at, opens_ready, shut_at, took_app};
use quictls::api_spec::qs_rest::{all_in, app_got};
use crate::met_run;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

/// The first bytes of `h[at]` name no connection there but life `j`.
#[verifier::opaque]
pub open spec fn names_no_other(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int) -> bool {
    dcid_of(ev_data(h[at])) matches Some(x) ==> forall|i: int| #![trigger ls[i]] alive(h, ls, at).contains(i) && i != j ==> x != ls[i].odcid && !issued_id(
        h, ls[i], x)
}

/// No key that life `l` has after the acts `a`, and may use, opens any packet of `d`, the coalesced ones too: none of a discarded space, and of
/// 1-RTT none before the handshake is complete (RFC 9001 §4.9, §5.7); of each, any generation, the number read against the largest opened (§5.3,
/// §5.4).
#[verifier::opaque]
pub open spec fn unread(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>) -> bool {
    &&& d.len() <= quic::aead::MAX_UDP_PAYLOAD
    &&& forall|off: nat| packet_at(d, off) ==> #[trigger] shut(h, cfg, l, a, d, off)
}

/// The same of the packet at `off` of `d`.
pub open spec fn shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat) -> bool {
    forall|k: PacketKind, g: nat| !discarded(h, cfg, l, a, k) && (k is OneRtt ==> hs_complete(h, cfg, l, a)) ==> (#[trigger] unprotected(h, cfg, l,
        a, d, off, k, g, largest_opened(a, k))) matches Ok((None, _))
}

/// The acts `a` opened a 1-RTT packet numbered `pn` under the keys of generation `g`.
pub open spec fn opened_app(a: Seq<Act>, pn: u64, g: nat) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } && p.kind is OneRtt && p.pn == pn && gen == g)
}

/// No key that life `l` has after the acts `a`, and may use, makes a connection error of the packet at `off` of `d`, and one of 1-RTT opens it only
/// as a number that the life opened under the same generation before: it may open as a repeated packet, or as an Initial or a Handshake one, or
/// not at all.
pub open spec fn clean(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat) -> bool {
    forall|k: PacketKind, g: nat| !discarded(h, cfg, l, a, k) && (k is OneRtt ==> hs_complete(h, cfg, l, a)) ==> ((#[trigger] unprotected(h, cfg, l,
        a, d, off, k, g, largest_opened(a, k))) matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> opened_app(a, p.pn, g))))
}

/// The same of every packet of `d`.
#[verifier::opaque]
pub open spec fn errless(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>) -> bool {
    &&& d.len() <= quic::aead::MAX_UDP_PAYLOAD
    &&& forall|off: nat| packet_at(d, off) ==> #[trigger] clean(h, cfg, l, a, d, off)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# Endpoints MAY skip this check if any
//# packet from a datagram is successfully processed.
/// `h[at]` names at most life `j`, whose keys make no error of it.
pub open spec fn own_errless(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int) -> bool {
    &&& names_no_other(h, ls, at, j)
    &&& forall|m: int| #[trigger] there_by(h, ls[j], at, m) ==> errless(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at]))
}

/// What no key opens, no key makes an error of.
pub proof fn lemma_unread_errless(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>)
    requires
        unread(h, cfg, l, a, d),
    ensures
        errless(h, cfg, l, a, d),
{
    reveal(unread);
    reveal(errless);
    assert forall|off: nat| packet_at(d, off) implies #[trigger] clean(h, cfg, l, a, d, off) by {
        assert(shut(h, cfg, l, a, d, off));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// `h[at]` names at most life `j`, which cannot decrypt it.
pub open spec fn own_unread(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int) -> bool {
    &&& names_no_other(h, ls, at, j)
    &&& forall|m: int| #[trigger] there_by(h, ls[j], at, m) ==> unread(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at]))
}

/// Life `l`, there when the turn of `h[at]` began and when it came, and not over: if the datagram is a Stateless Reset for it, that ended it, or it
/// takes no datagram from where this one came.
#[verifier::opaque]
pub open spec fn own_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && !gone_by(l, at) ==> exists|m: int| #[trigger]
        there_by(h, l, at, m) && had_by(l, at, m) && (was_over(h, cfg, l, m, at) || (!takes_from(h, l.acts.take(m), ev_peer(h[at])) && exists|e: int| #[trigger]
        brought(h, l, at, m, e)) || token_not(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at])) || reset_then(l, m, at))
}

/// Every datagram of the history that its life cannot decrypt and no other life is named by; and every one that its life's keys make no error of,
/// but for one that the server opened a packet of.
#[verifier::opaque]
pub open spec fn all_own_resets_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && own_unread(h, cfg, ls, at, j)
        ==> unlucky_turn(h, ls, at) || given_elsewhere(h, ls, at, j) || own_heard(h, cfg, ls[j], at)
    &&& forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && own_errless(h, cfg, ls, at, j)
        ==> unlucky_turn(h, ls, at) || given_elsewhere(h, ls, at, j) || own_heard(h, cfg, ls[j], at) || opened_by_one(ls, at)
}

// ---- the connection ------------------------------------------------------------------------------------------------------

/// No key of the log in use opens what no key of the acts opens.
#[verifier::spinoff_prover]
proof fn lemma_log_unread(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<quictls::glue::TlsCall>, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    key: quic::aead::SpecKeyPair)
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        key_is(log, k, g, key),
        !gone(cfg.chains, l.tp, log, k),
        k is OneRtt ==> done_at(cfg.chains, l.tp, log),
        packet_at(d, off),
        unread(h, cfg, l, l.acts, d),
    ensures
        unprotected_at(d, off, k, key, largest_got(log, k)) matches Ok((None, _)),
{
    hide(keys_of);
    hide(key_is);
    assert(keys_of(h, cfg, l, l.acts, k, g) == Some(key)) by {
        reveal(told_by);
        assert(log.take(log.len() as int) =~= log);
        crate::heard_fold::lemma_keys(h, cfg, l, l.acts, log, log.len() as int, k, g, key);
    }
    assert(norm(raw(h, l.acts)) == norm(log)) by {
        reveal(told_by);
    }
    lemma_in_use(h, cfg, l, l.acts, log, k);
    assert(shut(h, cfg, l, l.acts, d, off)) by {
        reveal(unread);
    }
    let x = quic::conn::space_idx(k);
    assert(Seq::new(3, |i: int| if i == x { keys_of(h, cfg, l, l.acts, k, g) } else { None }) =~= Seq::new(3, |i: int| if i == x { Some(key) } else { None }));
    assert(unprotected(h, cfg, l, l.acts, d, off, k, g, largest_opened(l.acts, k)) matches Ok((None, _)));
}

/// No key of the log in use makes an error of what no key of the acts does.
#[verifier::spinoff_prover]
proof fn lemma_log_errless(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<quictls::glue::TlsCall>, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    key: quic::aead::SpecKeyPair)
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        key_is(log, k, g, key),
        !gone(cfg.chains, l.tp, log, k),
        k is OneRtt ==> done_at(cfg.chains, l.tp, log),
        packet_at(d, off),
        errless(h, cfg, l, l.acts, d),
    ensures
        unprotected_at(d, off, k, key, largest_got(log, k)) matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> took_app(log, p.pn, g))),
{
    hide(keys_of);
    hide(key_is);
    assert(keys_of(h, cfg, l, l.acts, k, g) == Some(key)) by {
        reveal(told_by);
        assert(log.take(log.len() as int) =~= log);
        crate::heard_fold::lemma_keys(h, cfg, l, l.acts, log, log.len() as int, k, g, key);
    }
    assert(norm(raw(h, l.acts)) == norm(log)) by {
        reveal(told_by);
    }
    lemma_in_use(h, cfg, l, l.acts, log, k);
    assert(clean(h, cfg, l, l.acts, d, off)) by {
        reveal(errless);
    }
    let x = quic::conn::space_idx(k);
    assert(Seq::new(3, |i: int| if i == x { keys_of(h, cfg, l, l.acts, k, g) } else { None }) =~= Seq::new(3, |i: int| if i == x { Some(key) } else { None }));
    let r = unprotected(h, cfg, l, l.acts, d, off, k, g, largest_opened(l.acts, k));
    assert(r matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> opened_app(l.acts, p.pn, g))));
    if let Ok((Some(p), _)) = r {
        if k is OneRtt {
            lemma_app_taken(h, l.acts, log, p.pn, g);
        }
    }
}

/// A 1-RTT packet of the acts is one of the log in use, under the same generation.
#[verifier::spinoff_prover]
proof fn lemma_app_taken(h: Seq<Ev>, a: Seq<Act>, log: Seq<quictls::glue::TlsCall>, pn: u64, g: nat)
    requires
        norm(raw(h, a)) == norm(log),
        opened_app(a, pn, g),
    ensures
        took_app(log, pn, g),
{
    let x = raw(h, a);
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } && p.kind is OneRtt && p.pn == pn && gen == g);
    assert(x[i] == raw1(h, a[i]));
    crate::heard_fold::lemma_norm_here(x, i);
    crate::heard_fold::lemma_norm_len(x);
    crate::heard_fold::lemma_norm_len(log);
    let n = count(x.take(i));
    let m = crate::heard_fold::lemma_norm_at(log, n);
    crate::heard_fold::lemma_norm_here(log, m);
    assert(app_got(log[m]) == Some((pn, g)));
    reveal(took_app);
}

/// Keys the log has in use, the acts have not discarded.
#[verifier::spinoff_prover]
proof fn lemma_in_use(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<quictls::glue::TlsCall>, k: PacketKind)
    requires
        norm(raw(h, a)) == norm(y),
        !gone(cfg.chains, l.tp, y, k),
    ensures
        !discarded(h, cfg, l, a, k),
        hs_complete(h, cfg, l, a) == done_at(cfg.chains, l.tp, y),
        largest_opened(a, k) == largest_got(y, k),
{
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    lemma_largest_raw(h, a, k);
    lemma_got_same(raw(h, a), y, k);
    if k is Initial && discarded(h, cfg, l, a, k) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        let pn = a[i]->Opened_p.pn;
        assert(was_opened(a, PacketKind::Handshake, pn));
        lemma_opened_raw(h, a, PacketKind::Handshake, pn);
        lemma_got_same(raw(h, a), y, PacketKind::Handshake);
        assert(was_got(y, PacketKind::Handshake, pn));
    }
}

/// An open connection whose life's keys make no error of `d`, and that looks for its last 16 bytes, finds none in it and has its token in hand; and
/// where no key opens any packet of it, it opens nothing.
#[verifier::spinoff_prover]
proof fn lemma_shut_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, to: Addr, now: u64)
    requires
        slot_path(h, l.acts, s),
        addrs_apart(s.addrs),
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        all_in(s.q.kp, s.q.log),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, d, to),
        errless(h, cfg, l, l.acts, d),
    ensures
        quic::api::conn::conn_inv(s.q.h3s.conn),
        d.len() >= 21,
        ({
            let q = s.q;
            let rx = quic::api_spec::p4d_pipe::rx_of_kp(q.h3s.conn, q.keys, q.kp, q.failed_lh, quictls::api_spec::qs_kp::qs_nn(q), d, now).0;
            &&& unread(h, cfg, l, l.acts, d) ==> rx.packets.len() == 0
            &&& rx.error is None
            &&& rx.reset_tail == Some(d.subrange(d.len() - 16, d.len() as int))
        }),
        s.q.h3s.conn.v_reset_matches(d.subrange(d.len() - 16, d.len() as int)),
        held_at(s, d.subrange(d.len() - 16, d.len() as int), to),
{
    let q = s.q;
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    assert(quic::api::conn::conn_inv(q.h3s.conn) && crate::dropped::slot_fit(q)) by {
        crate::dropped::lemma_sound_fit(q);
        reveal(slot_sound);
    }
    lemma_opens(h, cfg, l, s);
    assert(!quic::api_spec::p4d_pipe::rx_over(q.kp, q.failed_lh)) by {
        reveal(slot_sound);
    }
    assert(d.len() <= quic::aead::MAX_UDP_PAYLOAD) by {
        reveal(errless);
    }
    assert(quictls::api_spec::qs_view::qs_keys_discarded(q)) by {
        reveal(slot_sound);
    }
    lemma_errless_walk(h, cfg, l, s, d, now);
    if unread(h, cfg, l, l.acts, d) {
        lemma_unread_walk(h, cfg, l, s, d, now);
    }
    lemma_token_held(h, cfg, l, s, d, to);
    assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
    lemma_held_match(q, d.skip(d.len() - 16));
}

#[verifier::spinoff_prover]
proof fn lemma_errless_walk(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, now: u64)
    requires
        view_known(h, cfg, l, s),
        opens_ready(s.q),
        quictls::api_spec::qs_view::qs_keys_discarded(s.q),
        all_in(s.q.kp, s.q.log),
        !quic::api_spec::p4d_pipe::rx_over(s.q.kp, s.q.failed_lh),
        21 <= d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        errless(h, cfg, l, l.acts, d),
    ensures
        ({
            let rx = quic::api_spec::p4d_pipe::rx_of_kp(s.q.h3s.conn, s.q.keys, s.q.kp, s.q.failed_lh, quictls::api_spec::qs_kp::qs_nn(s.q), d, now).0;
            &&& rx.error is None
            &&& rx.reset_tail == Some(d.subrange(d.len() - 16, d.len() as int))
        }),
{
    let q = s.q;
    assert forall|off: nat| quic::api_spec::opened::packet_at(d, off) implies #[trigger] errless_at(q, d, off) by {
        reveal(errless_at);
        assert forall|k: PacketKind, g: nat, key: quic::aead::SpecKeyPair| #[trigger] key_is(q.log, k, g, key) && !gone(q.tls.cfg, q.tls.tp, q.log, k)
            && (k is OneRtt ==> done_at(q.tls.cfg, q.tls.tp, q.log)) implies (unprotected_at(d, off, k, key, largest_got(q.log, k)) matches Ok((x, _))
            && (k is OneRtt ==> (x matches Some(p) ==> took_app(q.log, p.pn, g)))) by {
            lemma_errless_log(h, cfg, l, s, d, off, k, g, key);
        }
    }
    quictls::api_spec::qs_opens::lemma_errless_dropped(q, d, now);
}

#[verifier::spinoff_prover]
proof fn lemma_unread_walk(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, now: u64)
    requires
        view_known(h, cfg, l, s),
        opens_ready(s.q),
        quictls::api_spec::qs_view::qs_keys_discarded(s.q),
        !quic::api_spec::p4d_pipe::rx_over(s.q.kp, s.q.failed_lh),
        21 <= d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        unread(h, cfg, l, l.acts, d),
    ensures
        quic::api_spec::p4d_pipe::rx_of_kp(s.q.h3s.conn, s.q.keys, s.q.kp, s.q.failed_lh, quictls::api_spec::qs_kp::qs_nn(s.q), d, now).0.packets.len()
            == 0,
{
    let q = s.q;
    assert forall|off: nat| quic::api_spec::opened::packet_at(d, off) implies #[trigger] shut_at(q, d, off) by {
        reveal(shut_at);
        assert forall|k: PacketKind, g: nat, key: quic::aead::SpecKeyPair| #[trigger] key_is(q.log, k, g, key) && !gone(q.tls.cfg, q.tls.tp, q.log, k)
            && (k is OneRtt ==> done_at(q.tls.cfg, q.tls.tp, q.log)) implies unprotected_at(d, off, k, key, largest_got(q.log, k)) matches Ok((None,
            _)) by {
            lemma_unread_log(h, cfg, l, s, d, off, k, g, key);
        }
    }
    quictls::api_spec::qs_opens::lemma_unopened_dropped(q, d, now);
}

proof fn lemma_errless_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    key: quic::aead::SpecKeyPair)
    requires
        view_known(h, cfg, l, s),
        key_is(s.q.log, k, g, key),
        !gone(s.q.tls.cfg, s.q.tls.tp, s.q.log, k),
        k is OneRtt ==> done_at(s.q.tls.cfg, s.q.tls.tp, s.q.log),
        quic::api_spec::opened::packet_at(d, off),
        errless(h, cfg, l, l.acts, d),
    ensures
        unprotected_at(d, off, k, key, largest_got(s.q.log, k)) matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> took_app(s.q.log, p.pn,
            g))),
{
    hide(key_is);
    assert(s.q.log.len() > 0 && told_by(h, cfg.chains, l, s.q.log)) by {
        reveal(view_known);
        reveal(first_rx);
    }
    assert(s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp) by {
        reveal(view_known);
    }
    lemma_log_errless(h, cfg, l, s.q.log, d, off, k, g, key);
}

proof fn lemma_opens(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
    ensures
        opens_ready(s.q),
{
    reveal(slot_sound);
    reveal(view_known);
    quictls::api_spec::qs_opens::lemma_opens_ready(s.q);
}

proof fn lemma_unread_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    key: quic::aead::SpecKeyPair)
    requires
        view_known(h, cfg, l, s),
        key_is(s.q.log, k, g, key),
        !gone(s.q.tls.cfg, s.q.tls.tp, s.q.log, k),
        k is OneRtt ==> done_at(s.q.tls.cfg, s.q.tls.tp, s.q.log),
        quic::api_spec::opened::packet_at(d, off),
        unread(h, cfg, l, l.acts, d),
    ensures
        unprotected_at(d, off, k, key, largest_got(s.q.log, k)) matches Ok((None, _)),
{
    hide(key_is);
    assert(s.q.log.len() > 0 && told_by(h, cfg.chains, l, s.q.log)) by {
        reveal(view_known);
        reveal(first_rx);
    }
    assert(s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp) by {
        reveal(view_known);
    }
    lemma_log_unread(h, cfg, l, s.q.log, d, off, k, g, key);
}

/// `receive` of it resets the connection, unless the connection processes a packet of it, which it does of none that no key opens.
#[verifier::spinoff_prover]
proof fn lemma_receive_own(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, c: ConnId, old: SpecServer, d: Seq<u8>, from: Addr, now: u64,
    rnd: SpecRand, new: SpecServer)
    requires
        slot_path(h, l.acts, s),
        addrs_apart(s.addrs),
        view_known(h, cfg, l, s),
        old.slots.contains_key(c) && old.slots[c] == s,
        slot_sound(s.q),
        all_in(s.q.kp, s.q.log),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, d, from),
        errless(h, cfg, l, l.acts, d),
        delivered(old, c, d, from, now, rnd, new),
    ensures
        new.slots.contains_key(c),
        reset_now(Some(s.q), new.slots[c].q, d) || !unread(h, cfg, l, l.acts, d) && new.slots[c].q.h3s.conn.rx_log.len() > s.q.h3s.conn.rx_log.len(),
{
    let q = s.q;
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(
        old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(s.addrs.contains_key(path) && s.addrs[path] == from) by {
        reveal(holds_addr);
        lemma_shut_to(h, cfg, l, s, d, from, now);
    }
    lemma_shut_to(h, cfg, l, s, d, from, now);
    quictls::resets::lemma_receive_resets(q, d, path, now, rnd, new.slots[c].q, ev);
}

/// The unit took the datagram up and reset the connection of slot `c`.
#[verifier::opaque]
spec fn unit_reset(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    &&& reset_now(Some(old.slots[c].q), new.slots[c].q, ev_data(new.hist[old.hist.len() as int]))
    &&& new.hist.len() == old.hist.len() + 1 && new.hist.last() is Recv
}

/// The unit gave the datagram to the connection of slot `c`, which processed a packet of it.
#[verifier::opaque]
spec fn unit_processed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    &&& route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c)
    &&& new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len()
}

/// ... by the ID it names.
#[verifier::spinoff_prover]
proof fn lemma_own_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        slot_path(h, l.acts, old.slots[c]),
        addrs_apart(old.slots[c].addrs),
        u is Datagram,
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        view_known(h, cfg, l, old.slots[c]),
        slot_sound(old.slots[c].q),
        all_in(old.slots[c].q.kp, old.slots[c].q.log),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, u->Datagram_d, u->Datagram_from),
        errless(h, cfg, l, l.acts, u->Datagram_d),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        holds_addr(old.slots[c], u->Datagram_from),
        !shut_out(old.slots[c], u->Datagram_from),
    ensures
        new.slots.contains_key(c),
        unit_reset(old, new, c) || !unread(h, cfg, l, l.acts, u->Datagram_d) && unit_processed(old, u, new, c),
{
    hide(reset_now);
    reveal(unit_reset);
    reveal(unit_processed);
    let (d, from, t, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, t, rnd, new));
    lemma_receive_own(h, cfg, l, old.slots[c], c, old, d, from, t, rnd, new);
}

/// The unit that took it up reset the connection that the ID or the token leads to, or `receive` processed a packet of it.
#[verifier::spinoff_prover]
proof fn lemma_own_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        slot_path(h, l.acts, old.slots[c]),
        addrs_apart(old.slots[c].addrs),
        u is Datagram,
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        view_known(h, cfg, l, old.slots[c]),
        slot_sound(old.slots[c].q),
        all_in(old.slots[c].q.kp, old.slots[c].q.log),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, u->Datagram_d, u->Datagram_from),
        errless(h, cfg, l, l.acts, u->Datagram_d),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) || route_spec(old.route, u->Datagram_d) == SpecRoute::Reset(c),
        holds_addr(old.slots[c], u->Datagram_from),
        !shut_out(old.slots[c], u->Datagram_from),
    ensures
        new.slots.contains_key(c),
        unit_reset(old, new, c) || !unread(h, cfg, l, l.acts, u->Datagram_d) && unit_processed(old, u, new, c),
{
    reveal(unit_reset);
    reveal(unit_processed);
    let (d, from, t, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, t, rnd, new));
    lemma_shut_to(h, cfg, l, old.slots[c], d, from, t);
    if route_spec(old.route, d) == SpecRoute::Existing(c) {
        lemma_own_named(h, cfg, l, old, u, new, c);
    } else {
        assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
        lemma_reset_unit(old, u, new, c, t);
    }
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// The table leads the datagram to the life: by the ID it names, or by its token.
#[verifier::spinoff_prover]
proof fn lemma_own_route(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        names_no_other(h, ls, at, j),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        find_key(run[k].route.tokens, ev_data(h[at]).skip(ev_data(h[at]).len() - 16)) == Some(c),
        ev_data(h[at]).len() >= 21,
    ensures
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Reset(c),
{
    hide(server_ok_run);
    hide(run_ok);
    let (s, d) = (run[k], ev_data(h[at]));
    if let Some(x) = dcid_of(d) {
        if let Some(b) = find_key(s.route.cids, x) {
            lemma_named_is(h, cfg, run, units, ls, k, b, c, j, at, x);
            lemma_existing_route(s, d, c);
            return;
        }
    }
    lemma_reset_route(s, d, c);
}

proof fn lemma_existing_route(s: SpecServer, d: Seq<u8>, c: ConnId)
    requires
        dcid_of(d) matches Some(x) && find_key(s.route.cids, x) == Some(c),
    ensures
        route_spec(s.route, d) == SpecRoute::Existing(c),
{
}

/// The table leads the ID that the datagram names to the life's own slot.
#[verifier::spinoff_prover]
proof fn lemma_named_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, b: ConnId, c: ConnId, j: int,
    at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        names_no_other(h, ls, at, j),
        dcid_of(ev_data(h[at])) == Some(x),
        find_key(run[k].route.cids, x) == Some(b),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        b == c,
{
    hide(server_ok_run);
    hide(run_ok);
    crate::answers::lemma_named_slot(h, cfg, run, units, ls, k, b, x);
    let i = led_of(run, units, k).0.who[b];
    assert(i == j) by {
        reveal(names_no_other);
        assert(ls[i] == ls[i]);
    }
    lemma_one_leads(h, cfg, run, units, k, b, c, j, x);
}

/// Two slots named by the table that lead the one life are one.
#[verifier::spinoff_prover]
proof fn lemma_one_leads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId, c: ConnId, j: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        units[k] is Datagram,
        find_key(run[k].route.cids, x) == Some(b),
        led_of(run, units, k).0.who[b] == j,
    ensures
        b == c,
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    crate::id_table::lemma_ids_tied(h, cfg, run, units, k);
    let (s, w) = (run[k], led_of(run, units, k).0);
    assert(s.slots.contains_key(b)) by {
        reveal(crate::id_table::ids_tied);
        reveal(crate::id_table::ids_led);
    }
    assert(world_ok(s, w));
    assert(w.who.contains_key(b));
}

/// The unit that took it up reset the life.
#[verifier::spinoff_prover]
proof fn lemma_own_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        !(units[k] is Transmit || units[k] is Observe),
        reset_now(Some(run[k].slots[c].q), run[k + 1].slots[c].q, ev_data(run[k + 1].hist[run[k].hist.len() as int])),
        run[k + 1].hist.len() == run[k].hist.len() + 1 && run[k + 1].hist.last() is Recv,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, p) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    lemma_led_step(h, cfg, run, units, k);
    assert(r2 == led_next(old, u, new, p, r));
    lemma_reset_act(old, u, new, p, r, c, j);
    lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    lemma_then_on(r2.0.ls[j], ls[j], r.0.ls[j].acts.len() as int, old.hist.len() as int);
}

/// What the datagram's turn did to life `j`, which had done the acts `l.acts`: it ended it, or, where some key of it opens a packet, the server
/// opened one of it.
#[verifier::opaque]
spec fn turn_took(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, at: int, j: int) -> bool {
    reset_then(ls[j], l.acts.len() as int, at) || !unread(h, cfg, l, l.acts, ev_data(h[at])) && opened_by_one(ls, at)
}

/// Each 1-RTT packet the slot's log took is in the record of its key phase (`phases::keys_ok`).
#[verifier::spinoff_prover]
proof fn lemma_record_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
    ensures
        all_in(run[k].slots[c].q.kp, run[k].slots[c].q.log),
{
    assert(crate::phases::keys_ok(run));
    crate::phases::lemma_rested_at(run, k);
}

/// The connection was open, and the datagram a reset for it that its keys make no error of: it ended the connection, or the server processed a
/// packet of it.
#[verifier::spinoff_prover]
proof fn lemma_open_own(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        names_no_other(h, ls, at, j),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
        errless(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts, ev_data(h[at])),
        !shut_out(run[k].slots[c], ev_peer(h[at])),
    ensures
        given_elsewhere(h, ls, at, j) || turn_took(h, cfg, ls, led_of(run, units, k).0.ls[j], at, j),
{
    hide(server_ok_run);
    let (s, d, from) = (run[k], ev_data(h[at]), ev_peer(h[at]));
    let (q, l) = (s.slots[c].q, led_of(run, units, k).0.ls[j]);
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(q) && q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_record_held(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, l, s.slots[c], d, from);
    lemma_led_or_twice(h, cfg, run, units, ls, k, c, j, at);
    if !given_elsewhere(h, ls, at, j) {
        lemma_open_led(h, cfg, run, units, ls, k, c, j, at);
    }
}

/// The token leading to it alone.
#[verifier::spinoff_prover]
proof fn lemma_open_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        names_no_other(h, ls, at, j),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
        errless(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts, ev_data(h[at])),
        !shut_out(run[k].slots[c], ev_peer(h[at])),
        unit_ok(run[k], units[k], run[k + 1]),
        view_known(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c]),
        slot_sound(run[k].slots[c].q),
        all_in(run[k].slots[c].q.kp, run[k].slots[c].q.log),
        run[k].slots[c].q.v_conn_spec().v_tokens_in_sync(),
        !given_elsewhere(h, ls, at, j),
    ensures
        turn_took(h, cfg, ls, led_of(run, units, k).0.ls[j], at, j),
{
    hide(run_ok);
    hide(server_ok_run);
    let (d, from) = (ev_data(h[at]), ev_peer(h[at]));
    let l = led_of(run, units, k).0.ls[j];
    lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, l, run[k].slots[c], d, from);
    lemma_led_or_twice(h, cfg, run, units, ls, k, c, j, at);
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    lemma_own_route(h, cfg, run, units, ls, k, c, j, at);
    crate::reset_out::lemma_token_addr(h, cfg, run, units, k, c, j, d, from);
    // `lemma_open_unit`'s preconditions, each first: the call alone runs the solver past its limit.
    assert(server_ok_run(h, cfg, run, units));
    assert(run_ok(h, cfg, run, units));
    assert(lives_are(run, units, ls));
    assert(0 <= k < units.len());
    assert(at == run[k].hist.len());
    assert(at < h.len());
    assert(units[k] is Datagram);
    assert(units[k]->Datagram_d == ev_data(h[at]));
    assert(units[k]->Datagram_from == ev_peer(h[at]));
    assert(run[k].slots.contains_key(c));
    assert(led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j);
    assert(0 <= j < led_of(run, units, k).0.ls.len());
    assert(j < ls.len());
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(view_known(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c]));
    assert(slot_sound(run[k].slots[c].q));
    assert(all_in(run[k].slots[c].q.kp, run[k].slots[c].q.log));
    assert(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open);
    assert(run[k].slots[c].q.v_conn_spec().v_tokens_in_sync());
    assert(token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])));
    assert(errless(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts, ev_data(h[at])));
    assert(route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Reset(c));
    assert(holds_addr(run[k].slots[c], ev_peer(h[at])));
    assert(!shut_out(run[k].slots[c], ev_peer(h[at])));
    lemma_open_unit(h, cfg, run, units, ls, k, c, j, at);
}

/// The unit that took it up, the table leading it to the connection.
#[verifier::spinoff_prover]
proof fn lemma_open_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        unit_ok(run[k], units[k], run[k + 1]),
        view_known(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c]),
        slot_sound(run[k].slots[c].q),
        all_in(run[k].slots[c].q.kp, run[k].slots[c].q.log),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
        errless(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts, ev_data(h[at])),
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Reset(c),
        holds_addr(run[k].slots[c], ev_peer(h[at])),
        !shut_out(run[k].slots[c], ev_peer(h[at])),
        slot_path(h, led_of(run, units, k).0.ls[j].acts, run[k].slots[c]),
        addrs_apart(run[k].slots[c].addrs),
    ensures
        turn_took(h, cfg, ls, led_of(run, units, k).0.ls[j], at, j),
{
    hide(slot_path);
    hide(addrs_apart);
    hide(server_ok_run);
    hide(run_ok);
    reveal(turn_took);
    let (s, l) = (run[k], led_of(run, units, k).0.ls[j]);
    lemma_own_unit(h, cfg, l, s, units[k], run[k + 1], c);
    if unit_reset(s, run[k + 1], c) {
        lemma_dgram_unit(units[k]);
        lemma_open_reset(h, cfg, run, units, ls, k, c, j);
    } else {
        lemma_open_taken(h, cfg, run, units, ls, k, c, j, at);
    }
}

/// A datagram's unit is neither of these.
proof fn lemma_dgram_unit(u: Unit)
    requires
        u is Datagram,
    ensures
        !(u is Transmit || u is Observe),
{
}

/// The unit reset it.
#[verifier::spinoff_prover]
proof fn lemma_open_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        !(units[k] is Transmit || units[k] is Observe),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        unit_reset(run[k], run[k + 1], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(unit_reset);
    lemma_own_led(h, cfg, run, units, ls, k, c, j);
}

/// The datagram was given to the open connection of slot `c` (`met_run::gave_to`).
#[verifier::spinoff_prover]
proof fn lemma_gave_to(old: SpecServer, u: Unit, c: ConnId)
    requires
        u is Datagram,
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        old.slots.contains_key(c),
        !shut_out(old.slots[c], u->Datagram_from),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        met_run::gave_to(old, u, c),
{
}

/// `receive` processed a packet of it.
#[verifier::spinoff_prover]
proof fn lemma_open_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        unit_processed(run[k], units[k], run[k + 1], c),
        !shut_out(run[k].slots[c], units[k]->Datagram_from),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k + 1].slots.contains_key(c),
    ensures
        opened_by_one(ls, at),
{
    reveal(unit_processed);
    lemma_gave_to(run[k], units[k], c);
    lemma_own_taken(h, cfg, run, units, ls, k, c, j, at);
}

/// The server processed a packet of the datagram: the life has its act.
#[verifier::spinoff_prover]
proof fn lemma_own_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k + 1].slots.contains_key(c),
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() > run[k].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        opened_by_one(ls, at),
{
    lemma_opened_then(h, cfg, run, units, k, c, j, at);
    lemma_opened_later(h, cfg, run, units, ls, k + 1, j, at);
}

/// The unit's packet is an act of the life after it.
#[verifier::spinoff_prover]
proof fn lemma_opened_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k + 1].slots.contains_key(c),
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() > run[k].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        j < led_of(run, units, k + 1).0.ls.len(),
        opened_in_life(led_of(run, units, k + 1).0.ls[j], at),
{
    hide(server_ok_run);
    hide(run_ok);
    let (q, n) = (run[k].slots[c].q, run[k + 1].slots[c].q);
    let (l, m) = (led_of(run, units, k).0.ls[j], led_of(run, units, k + 1).0.ls[j]);
    lemma_own_acts(h, cfg, run, units, k, c, j);
    lemma_rx_both(h, cfg, run, units, k, c);
    lemma_opened_by(l, m, q.log, n.log, at, draw_ix(run[k].hist));
}

/// Life `z` opened a packet of `h[at]`.
spec fn opened_in_life(z: Life, at: int) -> bool {
    exists|i: int| 0 <= i < z.acts.len() && ((#[trigger] z.acts[i]) matches Act::Opened { at: n, .. } && n == at)
}

/// What a life did, it did: a packet opened then is one some life of the run opened.
#[verifier::spinoff_prover]
proof fn lemma_opened_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        opened_in_life(led_of(run, units, k).0.ls[j], at),
    ensures
        opened_by_one(ls, at),
{
    hide(server_ok_run);
    hide(led_of);
    let m = led_of(run, units, k).0.ls[j];
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    let i = choose|i: int| 0 <= i < m.acts.len() && ((#[trigger] m.acts[i]) matches Act::Opened { at: n, .. } && n == at);
    assert(ls[j].acts.take(m.acts.len() as int)[i] == ls[j].acts[i]);
    assert(ls[j].acts[i] == m.acts[i]);
}

/// The life after the unit has what the connection logged in it.
#[verifier::spinoff_prover]
proof fn lemma_own_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        run[k].slots[c].q.log.is_prefix_of(run[k + 1].slots[c].q.log),
        j < led_of(run, units, k + 1).0.ls.len(),
        led_of(run, units, k + 1).0.who.contains_key(c) && led_of(run, units, k + 1).0.who[c] == j,
        (led_of(run, units, k).0.ls[j].acts + heard_more(led_of(run, units, k).0.ls[j], run[k].slots[c].q.log, run[k + 1].slots[c].q.log,
            run[k].hist.len() as int, draw_ix(run[k].hist))).is_prefix_of(led_of(run, units, k + 1).0.ls[j].acts),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new));
    lemma_led_step(h, cfg, run, units, k);
    met_run::lemma_given_step(old, u, new, c);
    lemma_acts_kept(h, cfg, run, units, k, c, j);
}

/// The unit kept the slot's life its own.
#[verifier::spinoff_prover]
proof fn lemma_acts_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        0 <= k < units.len(),
        unit_step(run[k], units[k], run[k + 1]),
        world_ok(run[k], led_of(run, units, k).0),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < led_of(run, units, k + 1).0.ls.len(),
        (led_of(run, units, k).0.ls[j].acts + heard_more(led_of(run, units, k).0.ls[j], run[k].slots[c].q.log, run[k + 1].slots[c].q.log,
            run[k].hist.len() as int, draw_ix(run[k].hist))).is_prefix_of(led_of(run, units, k + 1).0.ls[j].acts),
{
    met_run::lemma_unit_acts(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), c);
}

/// The connection's record of the packets it processed is the log's, before the unit and after it.
#[verifier::spinoff_prover]
proof fn lemma_rx_both(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
    ensures
        run[k].slots[c].q.h3s.conn.rx_log.len() == got_pkts(run[k].slots[c].q.log).len(),
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() == got_pkts(run[k + 1].slots[c].q.log).len(),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(got_pkts);
    crate::gone_kept::lemma_rx_view(h, cfg, run, units, k, c);
    crate::gone_kept::lemma_rx_view(h, cfg, run, units, k + 1, c);
}

/// More packets in the log after the step: an act of the life says one was opened at `at`.
#[verifier::spinoff_prover]
proof fn lemma_opened_by(l: Life, m: Life, a: Seq<quictls::glue::TlsCall>, b: Seq<quictls::glue::TlsCall>, at: int, r: int)
    requires
        a.is_prefix_of(b),
        got_pkts(b).len() > got_pkts(a).len(),
        (l.acts + heard_more(l, a, b, at, r)).is_prefix_of(m.acts),
    ensures
        opened_in_life(m, at),
{
    hide(got_pkts);
    hide(heard_more);
    let p = got_pkts(b)[got_pkts(a).len() as int];
    assert(got_pkts(b).skip(got_pkts(a).len() as int)[0] == p);
    assert(m.acts.is_prefix_of(m.acts));
    met_run::lemma_entered_act(l, a, b, m, m, at, r, p);
    let i = choose|i: int| l.acts.len() <= i < m.acts.len() && ((#[trigger] m.acts[i]) matches Act::Opened { at: n, p: x, .. } && n == at && x == p);
    assert(m.acts[i] is Opened);
}

/// The server shut the datagram out: the life takes none from there.
#[verifier::spinoff_prover]
proof fn lemma_shut_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int) -> (e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        h[at] is Recv,
        run[k + 1].hist.len() == at + 1,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        shut_out(run[k].slots[c], ev_peer(h[at])),
    ensures
        brought(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, e),
        !takes_from(h, led_of(run, units, k).0.ls[j].acts, ev_peer(h[at])),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_here(h, cfg, run, units, ls, k, c, j, at);
    lemma_brought(h, cfg, run[k], c, w.ls[j], w2.ls[j], ls[j], at);
    lemma_takes_none(h, cfg, run, units, k, c, j, at);
    w2.ls[j].acts.len() as int
}

/// A life of an open connection takes no datagram from where its server shuts one out.
#[verifier::spinoff_prover]
proof fn lemma_takes_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        shut_out(run[k].slots[c], ev_peer(h[at])),
    ensures
        !takes_from(h, led_of(run, units, k).0.ls[j].acts, ev_peer(h[at])),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_view_known(h, cfg, run, units, k, c);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    crate::birthplace::lemma_homes(h, cfg, run, units, k);
    lemma_paths_there(h, cfg, run, units, k);
    reveal(view_known);
    crate::heard_out::lemma_shut_out(h, cfg, s, w, c, ev_peer(h[at]));
}

/// What the unit leaves of the history, where the datagram goes to a slot.
#[verifier::spinoff_prover]
proof fn lemma_heard_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, at: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        units[k]->Datagram_now == ev_now(h[at]),
        at == run[k].hist.len(),
        run[k].slots.contains_key(c),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Existing(c)
            || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
    ensures
        run[k + 1].hist.len() == at + 1,
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(unit_turn(run[k], units[k]));
}

/// One datagram, one life.
#[verifier::spinoff_prover]
proof fn lemma_one_own(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        own_errless(h, cfg, ls, at, j),
    ensures
        unlucky_turn(h, ls, at) || given_elsewhere(h, ls, at, j) || own_heard(h, cfg, ls[j], at) || !own_unread(h, cfg, ls, at, j)
            && opened_by_one(ls, at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (s, u) = (run[k], units[k]);
    assert(s.hist.is_prefix_of(h));
    if u is Dropped {
        let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        assert(unlucky(h, ls, r));
        return;
    }
    if until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at) {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        let c = lemma_there_then(h, cfg, run, units, ls, k, j, at);
        let w = led_of(run, units, k).0;
        let m = w.ls[j].acts.len() as int;
        assert(there_by(h, ls[j], at, m));
        lemma_same_reads(h, cfg, run, units, ls, k, j, at, m);
        if unread(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at])) {
            lemma_same_unread(h, cfg, run, units, ls, k, j, at, m);
        }
        if !(s.slots[c].q.h3s.conn.v_phase_spec() is Open) {
            crate::over_why::lemma_was_over(h, cfg, run, units, ls, k, c, j);
        } else if token_alone(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at])) {
            if shut_out(s.slots[c], ev_peer(h[at])) {
                // The table led it here, by the ID or by the token; either way the unit hears it from there.
                lemma_table_to(h, cfg, run, units, ls, k, c, j, at);
                if !given_elsewhere(h, ls, at, j) {
                    crate::reset_out::lemma_token_addr(h, cfg, run, units, k, c, j, ev_data(h[at]), ev_peer(h[at]));
                    lemma_heard_on(h, cfg, run, units, k, c, at);
                    let e = lemma_shut_life(h, cfg, run, units, ls, k, c, j, at);
                    assert(brought(h, ls[j], at, m, e));
                }
            } else {
                lemma_open_own(h, cfg, run, units, ls, k, c, j, at);
                reveal(turn_took);
            }
        } else {
            crate::reset_out::lemma_known_at(h, cfg, run, units, k, c);
        }
    }
    reveal(own_heard);
}

/// What the acts and the unread say at the view.
#[verifier::spinoff_prover]
proof fn lemma_same_reads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        m == led_of(run, units, k).0.ls[j].acts.len(),
        ls[j].acts.take(m) == led_of(run, units, k).0.ls[j].acts,
        errless(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at])),
    ensures
        errless(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts, ev_data(h[at])),
{
    hide(server_ok_run);
    let (l, z, d) = (led_of(run, units, k).0.ls[j], ls[j], ev_data(h[at]));
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    assert(l.odcid == z.odcid && l.tp == z.tp);
    lemma_errless_life(h, cfg, z, l, l.acts, d);
}

#[verifier::spinoff_prover]
proof fn lemma_same_unread(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        m == led_of(run, units, k).0.ls[j].acts.len(),
        ls[j].acts.take(m) == led_of(run, units, k).0.ls[j].acts,
        unread(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at])),
    ensures
        unread(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts, ev_data(h[at])),
{
    hide(server_ok_run);
    let (l, z, d) = (led_of(run, units, k).0.ls[j], ls[j], ev_data(h[at]));
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    assert(l.odcid == z.odcid && l.tp == z.tp);
    lemma_unread_life(h, cfg, z, l, l.acts, d);
}

/// Unread by one life, unread by any with the same parameters and first ID.
#[verifier::spinoff_prover]
proof fn lemma_unread_life(h: Seq<Ev>, cfg: SpecConfig, z: Life, l: Life, a: Seq<Act>, d: Seq<u8>)
    requires
        unread(h, cfg, z, a, d),
        l.tp == z.tp && l.odcid == z.odcid,
    ensures
        unread(h, cfg, l, a, d),
{
    reveal(unread);
    assert forall|off: nat| packet_at(d, off) implies #[trigger] shut(h, cfg, l, a, d, off) by {
        assert(shut(h, cfg, z, a, d, off));
        lemma_shut_same(h, cfg, z, l, a, d, off);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_shut_same(h: Seq<Ev>, cfg: SpecConfig, z: Life, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat)
    requires
        shut(h, cfg, z, a, d, off),
        l.tp == z.tp && l.odcid == z.odcid,
    ensures
        shut(h, cfg, l, a, d, off),
{
    hide(tls);
    hide(keys_of);
    hide(quic::protect::rfc_unprotect);
    crate::sealed::lemma_keys_life(h, cfg, z, l, a);
    crate::sealed::lemma_tls_life(h, cfg, z, l, a);
    assert forall|k: PacketKind, g: nat| !discarded(h, cfg, l, a, k) && (k is OneRtt ==> hs_complete(h, cfg, l, a)) implies (#[trigger]
        unprotected(h, cfg, l, a, d, off, k, g, largest_opened(a, k))) matches Ok((None, _)) by {
        assert(discarded(h, cfg, l, a, k) == discarded(h, cfg, z, a, k));
        assert(unprotected(h, cfg, z, a, d, off, k, g, largest_opened(a, k)) matches Ok((None, _)));
        assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, z, a, k, g));
    }
}

/// The same of what a life's keys make no error of.
#[verifier::spinoff_prover]
proof fn lemma_errless_life(h: Seq<Ev>, cfg: SpecConfig, z: Life, l: Life, a: Seq<Act>, d: Seq<u8>)
    requires
        errless(h, cfg, z, a, d),
        l.tp == z.tp && l.odcid == z.odcid,
    ensures
        errless(h, cfg, l, a, d),
{
    reveal(errless);
    assert forall|off: nat| packet_at(d, off) implies #[trigger] clean(h, cfg, l, a, d, off) by {
        assert(clean(h, cfg, z, a, d, off));
        lemma_clean_same(h, cfg, z, l, a, d, off);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_clean_same(h: Seq<Ev>, cfg: SpecConfig, z: Life, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat)
    requires
        clean(h, cfg, z, a, d, off),
        l.tp == z.tp && l.odcid == z.odcid,
    ensures
        clean(h, cfg, l, a, d, off),
{
    hide(tls);
    hide(keys_of);
    hide(quic::protect::rfc_unprotect);
    crate::sealed::lemma_keys_life(h, cfg, z, l, a);
    crate::sealed::lemma_tls_life(h, cfg, z, l, a);
    assert forall|k: PacketKind, g: nat| !discarded(h, cfg, l, a, k) && (k is OneRtt ==> hs_complete(h, cfg, l, a)) implies ((#[trigger]
        unprotected(h, cfg, l, a, d, off, k, g, largest_opened(a, k))) matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> opened_app(a, p.pn, g))))
        by {
        assert(discarded(h, cfg, l, a, k) == discarded(h, cfg, z, a, k));
        assert(unprotected(h, cfg, z, a, d, off, k, g, largest_opened(a, k)) matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> opened_app(a,
            p.pn, g))));
        assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, z, a, k, g));
    }
}

/// The table leads an open connection's datagram to it.
#[verifier::spinoff_prover]
proof fn lemma_table_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        names_no_other(h, ls, at, j),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
    ensures
        given_elsewhere(h, ls, at, j) || route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || route_spec(run[k].route, ev_data(h[at]))
            == SpecRoute::Reset(c),
{
    hide(server_ok_run);
    let (s, d) = (run[k], ev_data(h[at]));
    let q = s.slots[c].q;
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(q) && q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, led_of(run, units, k).0.ls[j], s.slots[c], d, ev_peer(h[at]));
    lemma_led_or_twice(h, cfg, run, units, ls, k, c, j, at);
    if !given_elsewhere(h, ls, at, j) {
        assert(d.len() >= 21) by {
            reveal(token_alone);
        }
        lemma_own_route(h, cfg, run, units, ls, k, c, j, at);
    }
}

/// Every one.
#[verifier::spinoff_prover]
pub proof fn lemma_all_own_resets_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        all_own_resets_heard(h, cfg, ls),
{
    hide(server_ok_run);
    reveal(all_own_resets_heard);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && own_unread(h, cfg, ls, at, j)
        implies unlucky_turn(h, ls, at) || given_elsewhere(h, ls, at, j) || own_heard(h, cfg, ls[j], at) by {
        assert forall|m: int| #[trigger] there_by(h, ls[j], at, m) implies errless(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at])) by {
            lemma_unread_errless(h, cfg, ls[j], ls[j].acts.take(m), ev_data(h[at]));
        }
        lemma_one_own(h, cfg, run, units, ls, at, j);
    }
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && own_errless(h, cfg, ls, at, j)
        implies unlucky_turn(h, ls, at) || given_elsewhere(h, ls, at, j) || own_heard(h, cfg, ls[j], at) || opened_by_one(ls, at) by {
        lemma_one_own(h, cfg, run, units, ls, at, j);
    }
}

} // verus!

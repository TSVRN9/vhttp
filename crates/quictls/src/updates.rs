//! RFC 9001 §6.1, §6.2 over a connection's life: what every `QuicServerApi` step but `transmit` does to the generation of its 1-RTT
//! keys while it stays open (`kp_went`): nothing, or one update that the client began in the datagram given.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::qs_walk::*;
use crate::glue::TlsCall;
use h3::message::SpecResponse;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::p4d::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::p4d_pipe::*;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use tls::flight::Level;

verus! {

/// The key phase as RFC 9001 §6 counts it: its generation, the first packet sent in it, and whether the client's update that began it is
/// yet to be acknowledged. Before the keys are installed, the first with nothing sent.
pub open spec fn kp_sum(kp: Option<SpecKeyPhase>) -> (nat, Option<u64>, bool) {
    match kp {
        Some(k) => (k.gen, k.first_tx, k.unacked_update is Some),
        None => (0, None, false),
    }
}

/// The client's update took `a` to `b`.
pub open spec fn sum_turned(a: (nat, Option<u64>, bool), b: (nat, Option<u64>, bool)) -> bool {
    !a.2 && b == (a.0 + 1, None::<u64>, true)
}

/// From the key phase `a` and the log `la` to `b` and `lb`, by the datagram `d` if any: the generation is the same or the client began the
/// next in `d`, and each packet taken was under keys no newer; the keys are installed once.
#[verifier::opaque]
pub open spec fn kp_went(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, d: Option<Seq<u8>>) -> bool {
    &&& log_ext(la, lb)
    &&& a is None && b is Some ==> !installed(la, Level::OneRtt) && installed(lb, Level::OneRtt)
    &&& b is Some ==> kp_sum(b) == kp_sum(a) || sum_turned(kp_sum(a), kp_sum(b)) && d is Some && began(lb, d->Some_0, top_gen(b))
    &&& b is Some || !installed(lb, Level::OneRtt) ==> gens_by(la, lb, top_gen(b))
}

/// One step after another.
#[verifier::spinoff_prover]
pub proof fn lemma_went_trans(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, c: Option<SpecKeyPhase>,
    lc: Seq<TlsCall>, d: Option<Seq<u8>>)
    requires
        a is Some ==> installed(la, Level::OneRtt),
        kp_went(a, la, b, lb, d),
        kp_went(b, lb, c, lc, d),
    ensures
        kp_went(a, la, c, lc, d),
{
    reveal(kp_went);
    lemma_ext_trans(la, lb, lc);
    if installed(la, Level::OneRtt) {
        lemma_ext_installed(la, lb, Level::OneRtt);
    }
    if installed(lb, Level::OneRtt) {
        lemma_ext_installed(lb, lc, Level::OneRtt);
    }
    if b is Some && d is Some && began(lb, d->Some_0, top_gen(b)) {
        lemma_began_ext(lb, lc, d->Some_0, top_gen(b));
    }
    if c is Some || !installed(lc, Level::OneRtt) {
        assert(top_gen(b) <= top_gen(c));
        lemma_gens_cat(la, lb, lc, top_gen(b), top_gen(c));
    }
}

pub proof fn lemma_gens_cat(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, t: nat, u: nat)
    requires
        gens_by(a, b, t),
        gens_by(b, c, u),
        t <= u,
        log_ext(b, c),
    ensures
        gens_by(a, c, u),
{
    reveal(gens_by);
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < c.len() implies gen_by(#[trigger] c[i], u) by {
        if i < b.len() {
            assert(c[i] == b[i]);
            assert(gen_by(b[i], t));
        }
    }
}

pub proof fn lemma_went_refl(a: Option<SpecKeyPhase>, l: Seq<TlsCall>, d: Option<Seq<u8>>)
    ensures
        kp_went(a, l, a, l, d),
{
    reveal(kp_went);
    reveal(gens_by);
    lemma_ext_refl(l);
}

/// A step that opens nothing: the keys are kept, forgotten, or installed.
#[verifier::spinoff_prover]
proof fn lemma_went_glue(a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        qs_kp_glue(a, b),
    ensures
        kp_went(a.kp, a.log, b.kp, b.log, d),
{
    reveal(kp_went);
    reveal(gens_by);
    reveal(no_rx);
    reveal(log_ext);
    if a.kp is None && b.kp is Some {
        reveal(one_rtt_from);
        reveal(installed);
    }
}

/// The packets of `d`.
#[verifier::spinoff_prover]
proof fn lemma_went_rx(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
        b.h3s.conn.v_phase_spec() is Open,
    ensures
        kp_went(a.kp, a.log, b.kp, b.log, Some(d)),
{
    crate::qsg::logrx::lemma_rx_ext(a, b, d);
    reveal(kp_went);
    reveal(rx_logged);
}

/// While it stays open, a step from `a` to `b` given the datagram `d`.
pub open spec fn updates_by(a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>) -> bool {
    (a.kp is Some ==> installed(a.log, Level::OneRtt)) && b.h3s.conn.v_phase_spec() is Open ==> kp_went(a.kp, a.log, b.kp, b.log, d)
}

/// After what came before, a step that opens nothing.
proof fn lemma_went_next(o: SpecQuicServer, a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        kp_went(o.kp, o.log, a.kp, a.log, d),
        qs_kp_glue(a, b),
    ensures
        kp_went(o.kp, o.log, b.kp, b.log, d),
{
    hide(qs_kp_glue);
    lemma_went_glue(a, b, d);
    lemma_went_trans(o.kp, o.log, a.kp, a.log, b.kp, b.log, d);
}

/// After what came before, the packets of `d`.
proof fn lemma_went_more(o: SpecQuicServer, a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        kp_went(o.kp, o.log, a.kp, a.log, Some(d)),
        rx_logged(a, b, d),
        b.h3s.conn.v_phase_spec() is Open,
    ensures
        kp_went(o.kp, o.log, b.kp, b.log, Some(d)),
{
    lemma_went_rx(a, b, d);
    lemma_went_trans(o.kp, o.log, a.kp, a.log, b.kp, b.log, Some(d));
}

/// AEAD_LIMIT_REACHED's close keeps the key phase and the log, and reopens nothing.
#[verifier::spinoff_prover]
proof fn lemma_close_open(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        b.kp == a.kp,
        b.log == a.log,
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
{
    crate::qsg::kp::lemma_aead_close_kept(a, b, now);
}

/// After what came before (`o` to `a`), the packets of `d` if `refed`, then a step that opens nothing.
#[verifier::opaque]
spec fn part_ok(refed: bool, d: Seq<u8>, a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer) -> bool {
    if refed { rx_logged(a, m, d) && qs_kp_glue(m, b) } else { b == a }
}

#[verifier::spinoff_prover]
proof fn lemma_part(o: SpecQuicServer, refed: bool, d: Seq<u8>, a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        a.h3s.conn.v_phase_spec() is Open ==> kp_went(o.kp, o.log, a.kp, a.log, Some(d)),
        part_ok(refed, d, a, m, b),
    ensures
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && kp_went(o.kp, o.log, b.kp, b.log, Some(d)),
{
    hide(qs_kp_glue);
    reveal(part_ok);
    if refed && b.h3s.conn.v_phase_spec() is Open {
        lemma_glue_open(m, b);
        assert(a.h3s.conn.v_phase_spec() is Open) by {
            reveal(rx_logged);
        }
        lemma_went_more(o, a, m, d);
        lemma_went_next(o, m, b, Some(d));
    }
}

/// The close and what follows it.
#[verifier::spinoff_prover]
proof fn lemma_end_part(o: SpecQuicServer, d: Option<Seq<u8>>, a: SpecQuicServer, c: SpecQuicServer, now: u64, b: SpecQuicServer)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        a.h3s.conn.v_phase_spec() is Open ==> kp_went(o.kp, o.log, a.kp, a.log, d),
        c.kp == a.kp && c.log == a.log,
        c.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
        qs_kp_glue(c, b),
    ensures
        b.h3s.conn.v_phase_spec() is Open ==> kp_went(o.kp, o.log, b.kp, b.log, d),
{
    hide(qs_kp_glue);
    if b.h3s.conn.v_phase_spec() is Open {
        lemma_glue_open(c, b);
        lemma_went_next(o, c, b, d);
    }
}

/// The conjunct of `qs_kp_glue` on the phase.
proof fn lemma_glue_open(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
{
}

/// `receive_mid_kp`'s steps that bear on the key phase.
#[verifier::spinoff_prover]
proof fn lemma_receive_front(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        qs_kp_glue(s1, s2),
        part_ok(refed, d, s2, s2b, s3),
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
{
    reveal(part_ok);
    !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// `receive`.
#[verifier::spinoff_prover]
proof fn lemma_receive_updates(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        updates_by(old, new, Some(d)),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let refed = lemma_receive_front(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if old.kp is Some ==> installed(old.log, Level::OneRtt) {
        if s1.h3s.conn.v_phase_spec() is Open {
            lemma_went_rx(old, s1, d);
        }
        lemma_end_part(old, Some(d), s1, s1, now, s2);
        lemma_part(old, refed, d, s2, s2b, s3);
        lemma_close_open(s3, s3c, now);
        lemma_end_part(old, Some(d), s3, s3c, now, new);
    }
}

/// `pump_mid_kp`'s.
#[verifier::spinoff_prover]
proof fn lemma_pump_front(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
    ensures
        refed ==> old.stash is Some,
        qs_kp_glue(old, s2),
        part_ok(refed, old.stash->Some_0.0, s2, s2b, s3),
        s3c.kp == s3.kp && s3c.log == s3.log,
        s3c.h3s.conn.v_phase_spec() is Open ==> s3.h3s.conn.v_phase_spec() is Open,
        qs_kp_glue(s3c, new),
{
    reveal(part_ok);
    if pump_refeeds(old, s2) {
        lemma_close_open(s3, s3c, now);
    }
    pump_refeeds(old, s2)
}

/// `pump_backlog`: the stash's.
#[verifier::spinoff_prover]
proof fn lemma_pump_updates(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        updates_by(old, new, stashed(old)),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    let refed = lemma_pump_front(old, now, r, new, s2, s2b, s3, s3c);
    let d = stashed(old);
    if old.kp is Some ==> installed(old.log, Level::OneRtt) {
        lemma_went_glue(old, s2, d);
        if refed {
            lemma_part(old, refed, d->Some_0, s2, s2b, s3);
        } else {
            reveal(part_ok);
        }
        lemma_end_part(old, d, s3, s3c, now, new);
    }
}

/// The datagram kept until the handshake completes.
pub open spec fn stashed(v: SpecQuicServer) -> Option<Seq<u8>> {
    match v.stash {
        Some(s) => Some(s.0),
        None => None,
    }
}

/// The key phase kept, or forgotten with the 1-RTT keys.
proof fn lemma_kept_updates(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.log == a.log,
        b.kp is None || kp_sum(b.kp) == kp_sum(a.kp) && a.kp is Some,
    ensures
        updates_by(a, b, None),
{
    reveal(kp_went);
    reveal(gens_by);
    lemma_ext_refl(a.log);
}

proof fn lemma_only_updates(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_h3s_only(a, b),
    ensures
        updates_by(a, b, None),
{
    if b.kp is None || a.kp is Some {
        lemma_kept_updates(a, b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_timeout_updates(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        updates_by(old, new, None),
{
    reveal(timeout_step);
    lemma_kept_updates(old, new);
}

/// Every step but `transmit` (`keys_run::lemma_key_step`'s steps).
pub proof fn lemma_update_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> updates_by(old, new, Some(d)),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) ==> updates_by(old, new, None),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> updates_by(old, new, stashed(old)),
        qs_h3s_only(old, new) ==> updates_by(old, new, None),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) ==> updates_by(old, new, None),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> updates_by(old, new, None),
        qs_retire_step(old, new) ==> updates_by(old, new, None),
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> updates_by(old, new, None),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> updates_by(old, new, None),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> updates_by(old, new, None),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> updates_by(old, new, None),
{
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies updates_by(old, new, Some(d)) by {
        lemma_receive_updates(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) implies updates_by(old, new, None) by {
        lemma_timeout_updates(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies updates_by(old, new, stashed(old)) by {
        lemma_pump_updates(old, now, r, new, ev, p);
    }
    if qs_h3s_only(old, new) {
        lemma_only_updates(old, new);
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) implies updates_by(old, new, None) by {
        reveal(qs_reset_step);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies updates_by(old, new, None) by {
        reveal(respond_step);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies updates_by(old, new, None) by {
        reveal(send_body_step);
    }
}

// ---- transmit ------------------------------------------------------------------------------------------------------------

/// A datagram polled of a connection whose handshake is complete, and which is still open after it, has 1-RTT packets alone.
#[verifier::spinoff_prover]
proof fn lemma_polled_1rtt(m: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, r, out),
        r is Some,
        m.h3s.conn.v_live(PacketKind::OneRtt),
        !m.h3s.conn.v_live(PacketKind::Initial) && !m.h3s.conn.v_live(PacketKind::Handshake),
    ensures
        forall|i: int| 0 <= i < new.h3s.conn.v_out_log().last().packets.len() ==> (#[trigger] new.h3s.conn.v_out_log().last().packets[i]).kind is OneRtt,
{
    reveal(qs_tx_kp);
    let l = new.h3s.conn.v_out_log().last();
    assert(v_transmit_ok(m.h3s.conn, new.h3s.conn, l));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(m.h3s.conn, new.h3s.conn, l);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_keyed(m.h3s.conn, PacketKind::Initial);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_keyed(m.h3s.conn, PacketKind::Handshake);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(m.h3s.conn, PacketKind::Initial);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(m.h3s.conn, PacketKind::Handshake);
    assert forall|i: int| 0 <= i < l.packets.len() implies (#[trigger] l.packets[i]).kind is OneRtt by {
        assert(m.h3s.conn.v_tx_keyed(l.packets[i].kind) || l.packets[i].kind is OneRtt);
    }
}

/// A datagram polled holds a packet, and a 1-RTT packet only as its last (RFC 9000 §12.2), whatever the connection's phase.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_shape(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        ({
            let ps = new.h3s.conn.v_out_log().last().packets;
            ps.len() > 0 && quic::conn::one_rtt_last(ps)
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, Some(p), out);
    reveal(qs_tx_kp);
    let l = new.h3s.conn.v_out_log().last();
    assert(v_transmit_ok(m.h3s.conn, new.h3s.conn, l));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(m.h3s.conn, new.h3s.conn, l);
}

/// A poll reopens nothing.
#[verifier::spinoff_prover]
proof fn lemma_polled_open(m: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, r, out),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        m.h3s.conn.v_phase_spec() is Open,
{
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some <==> dg is Some) && (dg matches Some(
        x,
    ) ==> r == Some(x.path));
    reveal(h3s_step_transmit);
    crate::qsg::recs::lemma_polled_last(m.h3s.conn, new.h3s.conn, now, dg);
}

/// `tx_turned` of a transmit from `old`: AEAD_LIMIT_REACHED's close when due (`m0`), the key update (`m`), the poll.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_turned(old: SpecQuicServer, now: u64, m0: SpecQuicServer, m: SpecQuicServer, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_complete_ok(old),
        old.h3s.conn.v_live(PacketKind::OneRtt) ==> !old.h3s.conn.v_live(PacketKind::Initial) && !old.h3s.conn.v_live(PacketKind::Handshake),
        qs_aead_close(old, m0, now),
        m.h3s == m0.h3s,
        qs_tx_kp(m, now, new, r, out),
    ensures
        crate::api_spec::qs_sealed::tx_turned(old, now, new, r is Some),
{
    reveal(crate::api_spec::qs_sealed::tx_turned);
    if r is Some && qs_updated(old, now, true).kp != old.kp {
        assert(old.h3s.conn.v_live(PacketKind::OneRtt));
        if new.h3s.conn.v_phase_spec() is Open {
            lemma_polled_open(m, now, new, r, out);
            assert(m0 == old) by {
                if m0 != old {
                    lemma_aead_ends(old, m0, now);
                }
            }
            lemma_polled_1rtt(m, now, new, r, out);
        }
    }
}

proof fn lemma_aead_ends(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
        b != a,
    ensures
        !(b.h3s.conn.v_phase_spec() is Open),
{
}

/// The key phase after the packets `ps` were sealed: the same generation, and the same altogether if none was a 1-RTT packet.
#[verifier::spinoff_prover]
proof fn lemma_sealed_sum(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    ensures
        ({
            let z = protect_keyed_kp(ps, keys, k).1;
            &&& z.gen == k.gen
            &&& (forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt)) ==> z == k
        }),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        lemma_sealed_sum(q, keys, k);
        assert(ps.last() == ps[ps.len() - 1]);
        if forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt) {
            assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]).kind is OneRtt) by {
                assert(q[i] == ps[i]);
            }
        }
    }
}

/// Some packet of `ps` is a 1-RTT one.
pub open spec fn has_1rtt(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt
}

/// What `transmit` does to the key phase of a connection it leaves open. `v` is the one its packets are sealed in: the one held, or, once a
/// packet of that was sent, the next, which seals 1-RTT packets alone. `ps` are its packets, if it gave any.
pub open spec fn tx_went(a: Option<SpecKeyPhase>, v: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, ps: Option<Seq<SpecOutPacket>>) -> bool {
    &&& kp_sum(v) == kp_sum(a) || kp_sum(a).1 is Some && top_gen(v) == top_gen(a) + 1 && (ps matches Some(x) && (x.len() > 0 ==> has_1rtt(x)))
    &&& b is Some ==> top_gen(b) == top_gen(v) && (ps is None || !has_1rtt(ps->Some_0) ==> kp_sum(b) == kp_sum(v))
}

/// `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_went(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        new.log == old.log && new.stash == old.stash,
        new.kp is Some ==> old.kp is Some,
        kp_sum(qs_updated(old, now, p is Some).kp) != kp_sum(old.kp) ==> old.tls.hs.phase is Complete,
        tx_went(old.kp, qs_updated(old, now, p is Some).kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    lemma_close_open(i, m, now);
    lemma_polled_open(m, now, new, p, out);
    lemma_went_sealed(m, now, new, p, out);
    if i.kp != old.kp {
        reveal(crate::api_spec::qs_sealed::tx_turned);
        let ps = new.h3s.conn.v_out_log().last().packets;
        assert(ps.len() > 0 ==> ps[0].kind is OneRtt);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_went_sealed(m: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, p, out),
    ensures
        new.log == m.log && new.stash == m.stash,
        new.kp is Some ==> {
            let ps = new.h3s.conn.v_out_log().last().packets;
            &&& m.kp is Some && top_gen(new.kp) == top_gen(m.kp)
            &&& p is None || !has_1rtt(ps) ==> kp_sum(new.kp) == kp_sum(m.kp)
        },
{
    reveal(qs_tx_kp);
    if p is Some && m.kp is Some {
        lemma_sealed_sum(new.h3s.conn.v_out_log().last().packets, m.keys, m.kp->Some_0);
    }
}

/// A transmit that gave a datagram leaves the connection open, or the datagram is only its close.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_open(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        p is Some,
    ensures
        new.h3s.conn.v_phase_spec() is Open || quic::conn::only_close(new.h3s.conn.v_out_log().last()),
{
    hide(conn_step_poll_transmit);
    let (m, dg) = crate::qsg::recs::lemma_recs_transmit(old, now, new, p, out);
    let c = new.h3s.conn;
    crate::qsg::recs::lemma_polled_last(m, c, now, dg);
    if m.v_phase_spec() is Open {
        lemma_ends_open(m, c, now, dg);
    }
}

proof fn lemma_ends_open(m: quic::api_spec::conn_view::SpecConn, c: quic::api_spec::conn_view::SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(m, c, now, dg),
        dg is Some,
        m.v_phase_spec() is Open,
    ensures
        c.v_phase_spec() is Open,
{
}

// ---- accept --------------------------------------------------------------------------------------------------------------

/// A connection just accepted: nothing taken under a newer generation than the first, which nothing was sent in.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_gens(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
        new.kp is Some || !installed(new.log, Level::OneRtt),
    ensures
        kp_sum(new.kp) == (0nat, None::<u64>, false),
        gens_by(Seq::empty(), new.log, 0),
{
    hide(qs_kp_glue);
    reveal(accepted_ok);
    let (s1, s2) = lemma_accept_mid(d, path, now, r, tp, new, ev);
    lemma_went_glue(s1, s2, None);
    lemma_went_glue(s2, new, None);
    lemma_went_trans(s1.kp, s1.log, s2.kp, s2.log, new.kp, new.log, None);
    reveal(kp_went);
    lemma_born_gens(s1.log, new, d);
    lemma_gens_cat(Seq::empty(), s1.log, new.log, 0, 0);
}

#[verifier::spinoff_prover]
proof fn lemma_accept_mid(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>) -> (s: (
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        s.0.kp is None,
        exists|e: TlsCall| rx_ext(#[trigger] seq![e], s.0.log, d) && e is Born,
        qs_kp_glue(s.0, s.1),
        qs_kp_glue(s.1, new),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
{
    hide(qs_kp_glue);
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    assert(rx_ext(seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }], s1.log, d)) by {
        reveal(born_logged);
    }
    assert(acts_ok(new.tls.cfg, new.tls.tp, new.log)) by {
        reveal(qs_kp_glue);
    }
    (s1, s2)
}

/// No 1-RTT packet is taken before the keys are installed (RFC 9001 §5.7).
#[verifier::spinoff_prover]
proof fn lemma_born_gens(a: Seq<TlsCall>, new: SpecQuicServer, d: Seq<u8>)
    requires
        exists|e: TlsCall| rx_ext(#[trigger] seq![e], a, d) && e is Born,
        log_ext(a, new.log),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
    ensures
        gens_by(Seq::empty(), a, 0),
{
    let b = new.log;
    let e = choose|e: TlsCall| rx_ext(#[trigger] seq![e], a, d) && e is Born;
    reveal(log_ext);
    reveal(gens_by);
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] is Installed) by {
        reveal(rx_ext);
        if i == 0 {
            assert(a[0] == seq![e][0]);
        } else {
            assert(rx_from(a[i], d));
        }
    }
    assert forall|i: int| 0 <= i < a.len() implies gen_by(#[trigger] a[i], 0) by {
        assert(b[i] == a[i]);
        if let TlsCall::Got { d: x, off, gen, seen, p } = a[i] {
            if p.kind is OneRtt {
                let j = lemma_got_keyed(new.tls.cfg, new.tls.tp, b, i);
                assert(b[j] == a[j]);
            }
        }
    }
}

/// A 1-RTT packet taken came after the keys' install.
#[verifier::spinoff_prover]
proof fn lemma_got_keyed(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, b: Seq<TlsCall>, i: int) -> (j: int)
    requires
        acts_ok(cfg, tp, b),
        0 <= i < b.len(),
        b[i] matches TlsCall::Got { p, .. } && p.kind is OneRtt,
    ensures
        0 <= j < i && b[j] is Installed,
{
    let y = b.take(i);
    assert(may_follow(cfg, tp, y, b[i])) by {
        reveal(acts_ok);
    }
    if let TlsCall::Got { d, off, gen, seen, p } = b[i] {
        lemma_got_key(cfg, tp, y, d, off, gen, seen, p);
    }
    let j = choose|j: int| #[trigger] installs(y, j, Level::OneRtt);
    j
}

proof fn lemma_got_key(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, y: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        got_ok(cfg, tp, y, d, off, gen, seen, p),
        p.kind is OneRtt,
    ensures
        exists|j: int| #[trigger] installs(y, j, Level::OneRtt),
{
    reveal(got_ok);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, y, d, off, gen, seen, p, key);
    lemma_take_key(cfg, tp, y, d, off, gen, seen, p, key);
}

#[verifier::spinoff_prover]
proof fn lemma_take_key(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, y: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain,
    key: SpecKeyPair)
    requires
        may_take(cfg, tp, y, d, off, gen, seen, p, key),
        p.kind is OneRtt,
    ensures
        exists|j: int| #[trigger] installs(y, j, Level::OneRtt),
{
    reveal(may_take);
}

} // verus!

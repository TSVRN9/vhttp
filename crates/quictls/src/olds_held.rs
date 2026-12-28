//! RFC 9001 §6.1, §6.5 over a connection's life: what every `QuicServerApi` step does to the receive keys before the current ones. Only the
//! timer takes them away, and only once their time is up (`kp_timeout_next`); a packet sets that time (`olds_held`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_second::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use h3::message::SpecResponse;
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
use quic::api::recovery::K_GRANULARITY_US;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::walk_held::*;
use quic::datagram::{PathId, SpecOutPacket};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;

verus! {

/// Keys just installed: nothing was opened under them.
pub open spec fn first_phase(x: SpecKeyPhase) -> bool {
    x.gen == 0 && x.prev_rx is None && x.first_rx is None && x.rx.len() == 0
}

/// From the key phase `a` to `b`, at the time `now`, by the packets of one datagram at most: `held_on`, from `a` or from keys installed
/// on the way.
#[verifier::opaque]
pub open spec fn olds_held(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, now: u64, w: u64) -> bool {
    b matches Some(y) ==> {
        ||| a matches Some(x) && held_on(x, y, now, w)
        ||| exists|x: SpecKeyPhase| first_phase(x) && #[trigger] held_on(x, y, now, w)
    }
}

/// What a step makes of its connection's probe timeout to time the keys: that of a connection whose handshake was complete. A step in which
/// it completes has another of its own, no less than the timer's granularity.
#[verifier::opaque]
pub open spec fn timed_by(v: SpecQuicServer) -> u64 {
    if v.h3s.conn.v_live(PacketKind::OneRtt) { v.h3s.conn.v_pto_spec() } else { K_GRANULARITY_US }
}

pub proof fn lemma_timed(v: SpecQuicServer)
    requires
        v.h3s.conn.v_pto_spec() >= K_GRANULARITY_US,
    ensures
        K_GRANULARITY_US <= timed_by(v) <= v.h3s.conn.v_pto_spec(),
{
    reveal(timed_by);
}

proof fn lemma_untimed(v: SpecQuicServer)
    requires
        !v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        timed_by(v) == K_GRANULARITY_US,
{
    reveal(timed_by);
}

proof fn lemma_olds_same(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, now: u64, w: u64)
    requires
        b is None || b == a,
    ensures
        olds_held(a, b, now, w),
{
    reveal(olds_held);
    if let Some(y) = b {
        lemma_held_refl(y, now, w);
    }
}

/// Of a longer probe timeout, so of a shorter one.
pub proof fn lemma_olds_less(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, now: u64, w: u64, v: u64)
    requires
        olds_held(a, b, now, w),
        v <= w,
    ensures
        olds_held(a, b, now, v),
{
    hide(held_on);
    reveal(olds_held);
    if let Some(y) = b {
        if a is Some && held_on(a->Some_0, y, now, w) {
            lemma_held_less(a->Some_0, y, now, w, v);
        } else {
            let x = choose|x: SpecKeyPhase| first_phase(x) && #[trigger] held_on(x, y, now, w);
            lemma_held_less(x, y, now, w, v);
        }
    }
}

pub proof fn lemma_olds_trans(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, c: Option<SpecKeyPhase>, now: u64, w: u64)
    requires
        olds_held(a, b, now, w),
        olds_held(b, c, now, w),
    ensures
        olds_held(a, c, now, w),
{
    hide(held_on);
    reveal(olds_held);
    if let Some(z) = c {
        if b is Some && held_on(b->Some_0, z, now, w) {
            let y = b->Some_0;
            if a is Some && held_on(a->Some_0, y, now, w) {
                lemma_held_trans(a->Some_0, y, z, now, w);
            } else {
                let x = choose|x: SpecKeyPhase| first_phase(x) && #[trigger] held_on(x, y, now, w);
                lemma_held_trans(x, y, z, now, w);
            }
        }
    }
}

/// A step that opens nothing.
proof fn lemma_olds_glue(a: SpecQuicServer, b: SpecQuicServer, now: u64, w: u64)
    requires
        qs_kp_glue(a, b),
    ensures
        olds_held(a.kp, b.kp, now, w),
{
    if a.kp is None && b.kp is Some {
        reveal(olds_held);
        let y = b.kp->Some_0;
        lemma_held_refl(y, now, w);
        assert(first_phase(y));
    } else {
        lemma_olds_same(a.kp, b.kp, now, w);
    }
}

/// The packets of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_olds_rx(c: quic::api_spec::conn_view::SpecConn, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair,
    d: Seq<u8>, now: u64, w: u64)
    requires
        w <= c.v_pto_spec(),
    ensures
        olds_held(kp, rx_of_kp(c, keys, kp, f, nn, d, now).1, now, w),
{
    hide(rx_of_kp);
    hide(held_on);
    reveal(olds_held);
    lemma_rx_held(c, keys, kp, f, nn, d, now);
    if let Some(k) = kp {
        lemma_held_less(k, rx_of_kp(c, keys, kp, f, nn, d, now).1->Some_0, now, c.v_pto_spec(), w);
    }
}

/// Those of the datagram given again once the handshake was complete.
#[verifier::spinoff_prover]
proof fn lemma_olds_refed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, p: PathId, now: u64, rand: Seq<u8>, w: u64)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, p, now, rand, b.h3s, b.kp, b.failed_lh),
        a.h3s.conn.v_phase_spec() is Open && !rx_over(a.kp, a.failed_lh) ==> w <= a.h3s.conn.v_pto_spec(),
    ensures
        olds_held(a.kp, b.kp, now, w),
{
    hide(rfc_unprotect_kp);
    reveal(h3s_step_refeed_kp);
    lemma_olds_same(a.kp, a.kp, now, w);
    if a.h3s.conn.v_phase_spec() is Open && !rx_over(a.kp, a.failed_lh) {
        lemma_olds_rx(a.h3s.conn, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now, w);
    }
}

/// Those of the datagram as it came.
#[verifier::spinoff_prover]
proof fn lemma_olds_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, p: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, p, now, rand, b.h3s, b.kp, b.failed_lh),
        a.h3s.conn.v_pto_spec() >= K_GRANULARITY_US,
    ensures
        olds_held(a.kp, b.kp, now, timed_by(a)),
{
    hide(qs_nn);
    hide(rx_of_kp);
    hide(pipe_receive_rx);
    reveal(h3s_step_receive_kp);
    lemma_timed(a);
    lemma_olds_rx(a.h3s.conn, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now, timed_by(a));
}

/// AEAD_LIMIT_REACHED's close keeps the key phase.
proof fn lemma_olds_close(a: SpecQuicServer, b: SpecQuicServer, now: u64, w: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        olds_held(a.kp, b.kp, now, w),
{
    crate::qsg::kp::lemma_aead_close_kept(a, b, now);
    lemma_olds_same(a.kp, b.kp, now, w);
}

/// What of `receive_mid_kp` bears on the key phase.
#[verifier::opaque]
pub open spec fn mid_parts(refed: bool, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer) -> bool {
    if refed {
        &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        &&& s2.h3s.conn.v_phase_spec() is Open && !rx_over(s2.kp, s2.failed_lh) ==> s2.h3s.conn.v_pto_spec() >= K_GRANULARITY_US
        &&& qs_kp_glue(s2b, s3)
    } else {
        s3 == s2
    }
}

/// The datagram given again, if it was.
#[verifier::spinoff_prover]
proof fn lemma_olds_mid(refed: bool, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        mid_parts(refed, d, path, now, r, s2, s2b, s3),
    ensures
        olds_held(s2.kp, s3.kp, now, K_GRANULARITY_US),
{
    hide(qs_kp_glue);
    reveal(mid_parts);
    let w = K_GRANULARITY_US;
    if refed {
        lemma_olds_refed(s2, s2b, d, path, now, r.refeed, w);
        lemma_olds_glue(s2b, s3, now, w);
        lemma_olds_trans(s2.kp, s2b.kp, s3.kp, now, w);
    } else {
        lemma_olds_same(s2.kp, s3.kp, now, w);
    }
}

/// The close and what follows it.
proof fn lemma_olds_end(a: Option<SpecKeyPhase>, s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer, now: u64, w: u64)
    requires
        olds_held(a, s3.kp, now, w),
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
    ensures
        olds_held(a, new.kp, now, w),
{
    hide(qs_kp_glue);
    hide(qs_aead_close);
    lemma_olds_close(s3, s3c, now, w);
    lemma_olds_trans(a, s3.kp, s3c.kp, now, w);
    lemma_olds_glue(s3c, new, now, w);
    lemma_olds_trans(a, s3c.kp, new.kp, now, w);
}

proof fn lemma_mid_floor(v: SpecQuicServer)
    requires
        mid_sound(v),
    ensures
        v.h3s.conn.v_phase_spec() is Open && !rx_over(v.kp, v.failed_lh) ==> v.h3s.conn.v_pto_spec() >= K_GRANULARITY_US,
{
    reveal(mid_sound);
    reveal(sound_here);
    if v.h3s.conn.v_phase_spec() is Open && !rx_over(v.kp, v.failed_lh) {
        lemma_pto_floor(v.h3s.conn);
    }
}

/// What of `receive_mid_kp` bears on the key phase, as it stands there.
#[verifier::spinoff_prover]
proof fn lemma_receive_steps(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
        qs_kp_glue(s1, s2),
        refed ==> !old.h3s.conn.v_live(PacketKind::OneRtt) && mid_sound(s2) && qs_kp_glue(s2b, s3) && h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp,
            s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        !refed ==> s3 == s2,
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
{
    !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
}

#[verifier::spinoff_prover]
proof fn lemma_receive_mids(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_pto_spec() >= K_GRANULARITY_US,
    ensures
        olds_held(old.kp, s1.kp, now, timed_by(old)),
        qs_kp_glue(s1, s2),
        refed ==> timed_by(old) == K_GRANULARITY_US,
        mid_parts(refed, d, path, now, r, s2, s2b, s3),
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
{
    hide(receive_mid_kp);
    hide(qs_nn);
    hide(qs_kp_glue);
    hide(qs_aead_close);
    let refed = lemma_receive_steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_olds_first(old, s1, d, path, now, r.conn);
    if refed {
        lemma_untimed(old);
        lemma_mid_floor(s2);
    }
    reveal(mid_parts);
    refed
}

/// `receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_olds_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.v_pto_spec() >= K_GRANULARITY_US,
    ensures
        olds_held(old.kp, new.kp, now, timed_by(old)),
{
    hide(receive_mid_kp);
    hide(qs_kp_glue);
    hide(qs_aead_close);
    let w = timed_by(old);
    let (s1, s2, s2b, s3, s3c) = lemma_receive_at(old, d, path, now, r, new, ev);
    let refed = lemma_receive_mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_olds_glue(s1, s2, now, w);
    lemma_olds_trans(old.kp, s1.kp, s2.kp, now, w);
    if refed {
        lemma_olds_mid(refed, d, path, now, r, s2, s2b, s3);
        lemma_olds_trans(old.kp, s2.kp, s3.kp, now, w);
    } else {
        reveal(mid_parts);
    }
    lemma_olds_end(old.kp, s3, s3c, new, now, w);
}

#[verifier::spinoff_prover]
proof fn lemma_receive_at(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>) -> (s: (
    SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        receive_mid_kp(old, d, path, now, r, new, ev, s.0, s.1, s.2, s.3, s.4),
{
    hide(receive_mid_kp);
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    (s1, s2, s2b, s3, s3c)
}

#[verifier::spinoff_prover]
proof fn lemma_pump_mids(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
    ensures
        qs_kp_glue(old, s2),
        mid_parts(refed, old.stash->Some_0.0, old.stash->Some_0.1, now, r, s2, s2b, s3),
        s3c.kp == s3.kp,
        qs_kp_glue(s3c, new),
{
    hide(qs_kp_glue);
    reveal(mid_parts);
    if pump_refeeds(old, s2) {
        crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    }
    pump_refeeds(old, s2)
}

/// `pump_backlog`: the packets of the datagram kept until the handshake was complete.
#[verifier::spinoff_prover]
pub proof fn lemma_olds_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        olds_held(old.kp, new.kp, now, K_GRANULARITY_US),
{
    hide(pump_mid_kp);
    hide(qs_kp_glue);
    let w = K_GRANULARITY_US;
    let (s2, s2b, s3, s3c) = lemma_pump_at(old, now, r, new, ev, p);
    let refed = lemma_pump_mids(old, now, r, new, s2, s2b, s3, s3c);
    lemma_olds_glue(old, s2, now, w);
    lemma_olds_mid(refed, old.stash->Some_0.0, old.stash->Some_0.1, now, r, s2, s2b, s3);
    lemma_olds_trans(old.kp, s2.kp, s3.kp, now, w);
    lemma_olds_glue(s3c, new, now, w);
    lemma_olds_trans(old.kp, s3c.kp, new.kp, now, w);
}

#[verifier::spinoff_prover]
proof fn lemma_pump_at(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat)) -> (s: (
    SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        pump_mid_kp(old, now, r, new, s.0, s.1, s.2, s.3),
{
    hide(pump_mid_kp);
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    (s2, s2b, s3, s3c)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# After this period, old read keys and their corresponding secrets
//# SHOULD be discarded.
/// `on_timeout`, the one step that drops the keys: with a packet opened under the newer ones, when their time is up.
pub proof fn lemma_olds_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        new.kp is None || old.kp is Some && new.kp == Some(kp_timeout_next(old.kp->Some_0, now)),
{
    reveal(timeout_step);
}

/// Sealing changes nothing of what was received.
pub open spec fn rx_same(a: SpecKeyPhase, b: SpecKeyPhase) -> bool {
    b.gen == a.gen && b.rx == a.rx && b.prev_rx == a.prev_rx && b.first_rx == a.first_rx && b.prev_until == a.prev_until
}

#[verifier::spinoff_prover]
proof fn lemma_rx_sealed(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    ensures
        rx_same(k, protect_keyed_kp(ps, keys, k).1),
    decreases ps.len(),
{
    hide(rfc_protect_kp);
    hide(quic::protect::rfc_protect);
    if ps.len() > 0 {
        lemma_rx_sealed(ps.drop_last(), keys, k);
    }
}

proof fn lemma_olds_sealed(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, now: u64, w: u64)
    ensures
        held_on(k, protect_keyed_kp(ps, keys, k).1, now, w),
{
    hide(protect_keyed_kp);
    lemma_rx_sealed(ps, keys, k);
}

/// `transmit`, which may begin the next phase: the keys replaced are held, and no packet has set their time.
#[verifier::spinoff_prover]
pub proof fn lemma_olds_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>, w: u64)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        olds_held(old.kp, new.kp, now, w),
{
    hide(protect_keyed_kp);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_olds_same(old.kp, old.kp, now, w);
    assert(olds_held(old.kp, i.kp, now, w)) by {
        reveal(olds_held);
    }
    lemma_olds_close(i, m, now, w);
    lemma_olds_trans(old.kp, i.kp, m.kp, now, w);
    reveal(qs_tx_kp);
    if p is Some && m.kp is Some {
        lemma_olds_sealed(new.h3s.conn.v_out_log().last().packets, m.keys, m.kp->Some_0, now, w);
        lemma_olds_same(m.kp, m.kp, now, w);
        assert(olds_held(m.kp, new.kp, now, w)) by {
            reveal(olds_held);
        }
    } else {
        lemma_olds_same(m.kp, new.kp, now, w);
    }
    lemma_olds_trans(old.kp, m.kp, new.kp, now, w);
}

/// The key phase forgotten, or kept as it was.
pub open spec fn olds_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.kp is None || b.kp == a.kp
}

pub proof fn lemma_olds_kept(a: SpecQuicServer, b: SpecQuicServer, now: u64, w: u64)
    requires
        olds_kept(a, b),
    ensures
        olds_held(a.kp, b.kp, now, w),
{
    lemma_olds_same(a.kp, b.kp, now, w);
}

/// Every other step (`updates::lemma_update_step`'s).
pub proof fn lemma_olds_others(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        qs_h3s_only(old, new) ==> olds_kept(old, new),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) ==> olds_kept(old, new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> olds_kept(old, new),
        qs_retire_step(old, new) ==> olds_kept(old, new),
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> olds_kept(old, new),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> olds_kept(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> olds_kept(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> olds_kept(old, new),
{
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) implies olds_kept(old, new) by {
        reveal(qs_reset_step);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies olds_kept(old, new) by {
        reveal(respond_step);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies olds_kept(old, new) by {
        reveal(send_body_step);
    }
}

} // verus!

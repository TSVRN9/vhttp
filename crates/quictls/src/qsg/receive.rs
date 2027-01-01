//! `receive` (T2's per-datagram step; legacy `receive_b` over `S` and `T`): the pipeline under the keys held, TLS's
//! step on the CRYPTO bytes it added, the refeed once TLS completed on this datagram, the stash (D13), then `settle`.
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_taken::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_second::{mid_sound, sound_here};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_late::{app_only, fed_then_app, only_app};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_heard::{heard, log_by};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ran::conn_moved;
#[cfg(verus_keep_ghost)]
use super::logrx::*;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use byteq::wipe::zeroed;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::conn::{conn_cids_by, conn_rec_kept, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::qs_rand_cids;

use super::apply::*;
use super::cost::*;
use super::feed::*;
use super::inv::*;
use super::pipe::*;
use super::tls_step::*;
use super::events::*;
use tls::hs_exec::EV_CAP;
use tls::api::TLS_SEND_MAX;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use crate::api::qs_rand;
use crate::glue::{Rand, MAX_FEED};
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use quic::aead::MAX_UDP_PAYLOAD;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::lemma_v_room_held_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
use quic::api::p4d::KeyPhaseApi;
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::lifecycle::Phase;
use super::settle::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_events, x_qs_bytes};
use quic::payload::PacketKind;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// The pipeline's charge with the key phase: the opening (RFC 9001 §6.6 counts it) and the key derivations.
pub open spec fn k_rx(d: nat) -> nat {
    k_bytes(d) + quic::protect::x_open_datagram(d) + x_kp_keys() + 2 * crate::keys::x_next_secret()
}

/// AEAD_LIMIT_REACHED's charge.
pub open spec fn x_aead() -> nat {
    k_bytes(0) + 3 * k_h3s()
}

/// `refeed`'s charge: the pipeline's refeed of `d`, then the 1-RTT feed of at most `max` bytes.
pub open spec fn x_refeed(d: nat, max: nat) -> nat {
    k_rx(d) + x_feed(Level::OneRtt, max) + k_h3s()
}

/// `refeed`'s outcome from `v0`: `s2b` after the pipeline's refeed, then the 1-RTT feed (`receive_mid`'s refeed half).
#[verifier::opaque]
pub open spec fn refeed_post(
    v0: SpecQuicServer,
    v: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    max: nat,
    s2b: SpecQuicServer,
) -> bool {
    &&& qsg_core_ok(v)
    &&& v == (SpecQuicServer {
        h3s: v.h3s,
        tls: v.tls,
        keys: v.keys, kp: v.kp, sec: v.sec,
        level: v.level,
        init_end: v.init_end,
        fed_i: v.fed_i,
        fed_h: v.fed_h,
        init_rx: v.init_rx,
        log: v.log,
        failed_lh: v.failed_lh,
        ..v0
    })
    &&& ended_ok(v0) ==> ended_ok(v)
    &&& qs_ensures_refeed(v0, v, d, path, now, r, max)
    &&& h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s, s2b.kp,
        s2b.failed_lh)
    &&& s2b.sec == sec_after(v0.kp, s2b.kp, v0.sec)
    &&& s2b == (SpecQuicServer { h3s: s2b.h3s, kp: s2b.kp, sec: s2b.sec, failed_lh: s2b.failed_lh, log: s2b.log, ..v0 })
    &&& rx_logged(v0, s2b, d)
    &&& conn_moved(v0.h3s.conn, s2b.h3s.conn, v0.log, s2b.log, path)
    &&& only_app(v0.log, s2b.log)
    &&& crate::api_spec::qs_taken::one_got(v0.log, s2b.log)
    &&& s2b.h3s.conn == v0.h3s.conn ==> s2b.log == v0.log
    &&& s2b.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(s2b.h3s.conn)
    &&& kp_ok(v)
    &&& qs_kp_glue(s2b, v)
    &&& crate::api_spec::tls_broke::tls_told(s2b, v)
    &&& exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb)
    &&& ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + d.len()
}

/// N9 (SCT-R10): the refeed issues from its draws only: the pipeline's (`r.refeed`), then the feed's.
pub proof fn lemma_refeed_post_cids(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64,
    r: SpecRand, max: nat, s2b: SpecQuicServer)
    requires
        refeed_post(v0, v, d, path, now, r, max, s2b),
    ensures
        conn_cids_by(v0.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
{
    reveal(refeed_post);
    crate::cids::lemma_refeed_cids(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s,
        s2b.kp, s2b.failed_lh);
    crate::cids::lemma_cids_by_rand(v0.h3s.conn, s2b.h3s.conn, r.refeed, r);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb);
    lemma_cids_by_trans(v0.h3s.conn, s2b.h3s.conn, v.h3s.conn, qs_rand_cids(r));
}

/// `rx_post` up to TLS's step.
pub open spec fn rx_half(v0: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand) -> bool {
    &&& h3s_step_receive_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.conn, s1.h3s, s1.kp,
        s1.failed_lh)
    &&& s1.sec == sec_after(v0.kp, s1.kp, v0.sec)
    &&& s1 == (SpecQuicServer { h3s: s1.h3s, kp: s1.kp, sec: s1.sec, failed_lh: s1.failed_lh, log: s1.log, ..v0 })
    &&& rx_logged(v0, s1, d)

    &&& conn_moved(v0.h3s.conn, s1.h3s.conn, v0.log, s1.log, path)
    &&& young_first(v0, s1)
    &&& s1.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(s1.h3s.conn)
    &&& crate::api_spec::qs_drops::rx_placed(v0, s1, d, path, now, r.conn)
    &&& qs_ensures_tls_step(s1, s2, now, r, feed_max(d))
    &&& s2.stash == s1.stash
    &&& qs_kp_glue(s1, s2)
    &&& crate::api_spec::tls_broke::tls_told(s1, s2)
}

/// `rx_post`'s refeed, from `s2` through `s2b` to `v`.
pub open spec fn refed_half(s2: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand) -> bool {
    &&& qs_ensures_refeed(s2, v, d, path, now, r, feed_max(d))
    &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
        s2b.failed_lh)
    &&& s2b.sec == sec_after(s2.kp, s2b.kp, s2.sec)
    &&& s2b == (SpecQuicServer { h3s: s2b.h3s, kp: s2b.kp, sec: s2b.sec, failed_lh: s2b.failed_lh, log: s2b.log, ..s2 })
    &&& rx_logged(s2, s2b, d)
    &&& conn_moved(s2.h3s.conn, s2b.h3s.conn, s2.log, s2b.log, path)
    &&& s2b.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(s2b.h3s.conn)

    &&& only_app(s2.log, s2b.log)
    &&& crate::api_spec::qs_taken::one_got(s2.log, s2b.log)
    &&& qs_kp_glue(s2b, v)
    &&& crate::api_spec::tls_broke::tls_told(s2b, v)
    &&& exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb)
    &&& v.stash == s2.stash
}

/// `receive`'s steps before the stash (`receive_mid` up to `s3 = v`), and what `settle` needs of `v`.
#[verifier::opaque]
pub open spec fn rx_post(
    v0: SpecQuicServer,
    v: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
) -> bool {
    &&& rx_half(v0, s1, s2, d, path, now, r)
    &&& if !v0.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        mid_sound(s2) && refed_half(s2, s2b, v, d, path, now, r)
    } else {
        s2b == s2 && v == s2
    }
    &&& qsg_core_ok(v)
    &&& ended_ok(v)
    &&& kp_ok(v)
    &&& v.stash == v0.stash
    &&& v.keys.len() == 3
    &&& v.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v.h3s.conn)
    &&& v_loads_ok(v.h3s.conn)
    &&& ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + 2 * d.len()
}

/// A packet taken after TLS was called is one of the refeed's.
#[verifier::spinoff_prover]
proof fn lemma_rx_fed_app(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer)
    requires
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
    ensures
        fed_then_app(v0.log, v.log),
{
    let e = lemma_rx_runs(v0, v, d, path, now, r, s1, s2, s2b);
    lemma_fed_app(v0.log, s1.log, s2.log, e, v.log, d, r.tls);
}

/// The log's runs after the datagram's packets and TLS's step; `e` is where the refeed's packets end.
#[verifier::spinoff_prover]
proof fn lemma_rx_runs(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer) -> (e: Seq<TlsCall>)
    requires
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
    ensures
        rx_ext(v0.log, s1.log, d),
        log_by(s1.log, s2.log, None, r.tls),
        log_ext(s2.log, e),
        only_app(s2.log, e),
        log_by(e, v.log, None, r.tls),
{
    assert(rx_half(v0, s1, s2, d, path, now, r) && (if !v0.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        refed_half(s2, s2b, v, d, path, now, r)
    } else {
        v == s2
    })) by {
        reveal(rx_post);
    }
    assert(rx_ext(v0.log, s1.log, d)) by {
        reveal(crate::api_spec::qs_taken::rx_logged);
    }
    if !v0.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refed_runs(s2, s2b, v, d, path, now, r);
        s2b.log
    } else {
        reveal(only_app);
        crate::api_spec::qs_held::lemma_ext_refl(s2.log);
        crate::api_spec::qs_heard::lemma_by_refl(s2.log, None, r.tls);
        s2.log
    }
}

proof fn lemma_refed_runs(s2: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand)
    requires
        refed_half(s2, s2b, v, d, path, now, r),
    ensures
        log_ext(s2.log, s2b.log),
        only_app(s2.log, s2b.log),
        log_by(s2b.log, v.log, None, r.tls),
{
    hide(h3s_step_refeed_kp);
    reveal(crate::api_spec::qs_taken::rx_logged);
    reveal(crate::api_spec::qs_taken::rx_ext);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
    assert(log_by(s2b.log, v.log, None, r.tls));
}

/// The log's four runs: the datagram's packets, TLS's step, the refeed's packets, its feed.
proof fn lemma_fed_app(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, e: Seq<TlsCall>, f: Seq<TlsCall>, d: Seq<u8>, rt: Seq<u8>)
    requires
        rx_ext(a, b, d),
        log_by(b, c, None, rt),
        log_ext(c, e),
        only_app(c, e),
        log_by(e, f, None, rt),
    ensures
        fed_then_app(a, f),
{
    reveal(fed_then_app);
    reveal(only_app);
    reveal(log_ext);
    reveal(crate::api_spec::qs_taken::rx_ext);
    reveal(crate::api_spec::qs_heard::log_by);
    assert forall|i: int, k: int| a.len() <= i < k < f.len() && (#[trigger] f[i]) is Fed && (#[trigger] f[k]) is Got implies app_only(f[k]) by {
        if i < b.len() {
            assert(f[i] == b[i]);
            assert(rx_from(b[i], d));
        }
        if k < c.len() {
            assert(f[k] == c[k]);
            assert(heard(c[k], b.len(), None, rt));
        } else if k < e.len() {
            assert(f[k] == e[k]);
            assert(app_only(e[k]));
        } else {
            assert(heard(f[k], e.len(), None, rt));
        }
    }
}

/// What `receive` reads of `rx_post`.
proof fn lemma_rx_post_ok(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer)
    requires
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
    ensures
        qsg_core_ok(v),
        ended_ok(v),
        kp_ok(v),
        v.stash == v0.stash,
        v.keys.len() == 3,
        v.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v.h3s.conn),
        v_loads_ok(v.h3s.conn),
        ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + 2 * d.len(),
{
    reveal(rx_post);
}

/// `receive`'s steps before `settle`: TLS's and the refeed's (`v3`, with `mid` between them), the AEAD limit's close
/// (`v3c`) and the stash (`v4`).
#[verifier::opaque]
spec fn rx_kept(v0: SpecQuicServer, v4: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    mid: (SpecQuicServer, SpecQuicServer, SpecQuicServer), v3: SpecQuicServer, v3c: SpecQuicServer, spare: bool) -> bool {
    &&& rx_post(v0, v3, d, path, now, r, mid.0, mid.1, mid.2)
    &&& v3c == (SpecQuicServer { h3s: v3c.h3s, ..v3 })
    &&& qs_aead_close(v3, v3c, now)
    &&& v_fed_kept(v3c.h3s.conn, v3.h3s.conn)
    &&& v3c.h3s.conn.v_crypto_kept(v3.h3s.conn)
    &&& kp_ok(v3c)
    &&& v4 == (SpecQuicServer { stash: v4.stash, ..v3c })
    &&& v4.stash == if spare { None } else { stash_after(v0, v3c, d, path) }
    &&& unopened_stood(v0, v3c, d, now)
}

/// Where no packet of the datagram opened, the handshake got no byte.
#[verifier::spinoff_prover]
proof fn lemma_rx_unopened(v0: SpecQuicServer, v3: SpecQuicServer, v3c: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer)
    requires
        rx_post(v0, v3, d, path, now, r, s1, s2, s2b),
        v0.keys.len() == 3,
        v_fed_kept(v3c.h3s.conn, v3.h3s.conn),
        quic::api::conn::conn_inv(v0.h3s.conn),
        quic::api::conn::conn_inv(v3c.h3s.conn),
    ensures
        unopened_stood(v0, v3c, d, now),
{
    reveal(rx_post);
    if v0.stash is Some && hs_waits(v3c) && opened_none(v0, d, now) {
        super::stash::lemma_unopened_pass(v0, d, path, now, r.conn, s1);
        assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
        super::stash::lemma_stood(v0, v3c);
    }
}

/// `receive_kept`'s end: what holds after the AEAD limit's close (`v3c`) holds after the stash (`v4`), too.
#[verifier::spinoff_prover]
proof fn lemma_kept_end(v0: SpecQuicServer, v3: SpecQuicServer, v3c: SpecQuicServer, v4: SpecQuicServer, d: Seq<u8>, path: PathId,
    now: u64, r: SpecRand, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, spare: bool)
    requires
        rx_post(v0, v3, d, path, now, r, s1, s2, s2b),
        v0.keys.len() == 3,
        quic::api::conn::conn_inv(v0.h3s.conn),
        quic::api::conn::conn_inv(v3c.h3s.conn),
        v3c == (SpecQuicServer { h3s: v3c.h3s, ..v3 }),
        qs_aead_close(v3, v3c, now),
        qsg_core_ok(v3c),
        v_fed_kept(v3c.h3s.conn, v3.h3s.conn),
        v3c.h3s.conn.v_crypto_kept(v3.h3s.conn),
        v3c.h3s.conn.v_out_log() == v3.h3s.conn.v_out_log(),
        kp_step(v3, v3c),
        kp_pre(v3c),
        v4 == (SpecQuicServer { stash: v4.stash, ..v3c }),
        v4.stash == if spare { None } else { stash_after(v0, v3c, d, path) },
    ensures
        qsg_core_ok(v4),
        ended_ok(v4),
        v4.keys.len() == 3,
        kp_pre(v4),
        v4.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v4.h3s.conn),
        v_loads_ok(v4.h3s.conn),
        qs_events(v4) <= qs_events(v0) + 2 * d.len(),
        rx_kept(v0, v4, d, path, now, r, (s1, s2, s2b), v3, v3c, spare),
{
    lemma_rx_post_ok(v0, v3, d, path, now, r, s1, s2, s2b);
    lemma_rx_unopened(v0, v3, v3c, d, path, now, r, s1, s2, s2b);
    lemma_ended_kept(v3c, v3);
    lemma_stash_pre(v3c, v4);
    reveal(rx_kept);
}

/// The stash alone moves nothing the invariant reads.
proof fn lemma_stash_pre(v3c: SpecQuicServer, v4: SpecQuicServer)
    requires
        ended_ok(v3c),
        kp_pre(v3c),
        v4 == (SpecQuicServer { stash: v4.stash, ..v3c }),
    ensures
        ended_ok(v4),
        kp_pre(v4),
{
    lemma_ended_same(v4, v3c);
    lemma_frames_refl(v3c.h3s.conn);
    lemma_kp_same(v3c, v4);
    lemma_kp_step_pre(v3c, v4);
}

/// `settle` past the stash, from the state before it.
proof fn lemma_stash_glue(v3c: SpecQuicServer, v4: SpecQuicServer, v: SpecQuicServer)
    requires
        kp_ok(v3c),
        v4 == (SpecQuicServer { stash: v4.stash, ..v3c }),
        kp_step(v4, v),
    ensures
        qs_kp_glue(v3c, v),
{
    lemma_frames_refl(v3c.h3s.conn);
    lemma_kp_same(v3c, v4);
    lemma_kp_step_trans(v3c, v4, v);
    lemma_kp_step_glue(v3c, v);
}

/// `receive`'s relation from its steps: those before the stash, then `settle`.
#[verifier::spinoff_prover]
proof fn lemma_received(v0: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, v: SpecQuicServer,
    ev: Seq<AppEvent>, mid: (SpecQuicServer, SpecQuicServer, SpecQuicServer), v3: SpecQuicServer, v3c: SpecQuicServer,
    v4: SpecQuicServer, spare: bool)
    requires
        rx_kept(v0, v4, d, path, now, r, mid, v3, v3c, spare),
        qs_ensures_settle(v4, v, Seq::empty(), ev),
        kp_step(v4, v),
        v == (SpecQuicServer { h3s: v.h3s, keys: v.keys, kp: v.kp, sec: v.sec, ..v4 }),
        ev.len() <= qs_ev_cap(),
        h3s_held_ok(v.h3s),
        crate::api_spec::qs_tls::ran_ok(v.log, v.tls),
        crate::api_spec::tls_broke::unbroken(v),
        crate::api_spec::qs_credit::few_told(v),
        crate::api_spec::qs_link::rx_pkts(v.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(v.log),
        crate::api_spec::qs_gone::gone_told(v),
        crate::api_spec::qs_view::peer_told(v.h3s.conn, v.tls),
        crate::api_spec::qs_gone::timer_told(v0),
        quic::conn::conn_ld_ok(v0.v_conn_spec()) && quic::conn::conn_ld_ok(v.v_conn_spec()),
        crate::api_spec::qs_keyed::keyed(v),
        v.h3s.conn.v_phase_spec() is Open && v.tls.hs.phase is Complete ==> v.h3s.conn.v_live(PacketKind::OneRtt),
        v0.v_conn_spec().v_phase_spec() is Open ==> conn_inv(v0.h3s.conn),
        v.v_conn_spec().v_phase_spec() is Open ==> conn_inv(v.h3s.conn),
        quic::api_spec::conn_fed::trs_lawful(v0.v_conn_spec()),
        quic::api_spec::conn_fed::trs_lawful(v.v_conn_spec()),
        v.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(v.v_conn_spec()),
    ensures
        receive_step(v0, d, path, now, r, v, ev),
        !spare ==> crate::api_spec::qs_step::stash_kept(v0, d, path, now, r, v, ev),
        spare ==> v.stash is None,
        receive_mid_kp(v0, d, path, now, r, v, ev, mid.0, mid.1, mid.2, v3, v3c),
{
    reveal(rx_kept);
    reveal(rx_post);
    reveal(receive_step);
    reveal(crate::api_spec::qs_step::both_kept);
    reveal(crate::api_spec::qs_step::stash_kept);
    let (s1, s2, s2b) = mid;
    lemma_stash_glue(v3c, v4, v);
    assert(SpecQuicServer { stash: v.stash, ..v3c } == v4);
    assert(receive_mid_kp(v0, d, path, now, r, v, ev, s1, s2, s2b, v3, v3c));
    lemma_receive_tls(v0, d, path, now, r, v, ev, s1, s2, s2b, v3, v3c);
    lemma_receive_heard(v0, d, path, now, r, v, ev, s1, s2, s2b, v3, v3c);
    lemma_rx_fed_app(v0, v3, d, path, now, r, s1, s2, s2b);
}

/// What `receive_tls` says of its two passes: `shut`, that one ended an open connection, and behind an open one nothing
/// was refused (`told_marks::lemma_receive_shut_said`).
#[verifier::opaque]
pub open spec fn pipes_said(v0: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, shut: bool) -> bool {
    let refed = !v0.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    &&& s1.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(s1.log)
    &&& refed && s2b.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(s2b.log)
    &&& shut == ((v0.h3s.conn.v_phase_spec() is Open && !(s1.h3s.conn.v_phase_spec() is Open)) || (refed && s2.h3s.conn.v_phase_spec() is Open
        && !(s2b.h3s.conn.v_phase_spec() is Open)))
}

/// `receive_tls`'s charge: the completion getter twice, the pipeline, TLS's step and the refeed.
pub open spec fn x_rx(d: nat, max: nat) -> nat {
    5 * k_h3s() + k_rx(d) + x_tls_step(max) + x_refeed(d, max)
}

/// The stash's charge: nine getters, two of them before the datagram, the old datagram's free (one allocation), the new one's allocation, its zeroed
/// bytes and its copy (ruling QSG-R7).
pub open spec fn x_stash(d: nat) -> nat {
    10 * k_h3s() + 2 * d + 2
}

/// A datagram's CRYPTO bytes do not reopen a connection.
proof fn lemma_g_phase(c: SpecConn, o: SpecConn, g: nat)
    requires
        c.v_crypto_kept_g(o, g),
    ensures
        !(o.v_phase_spec() is Open) ==> !(c.v_phase_spec() is Open),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept_g(c, o, g);
    lemma_kept_told(c, o, None, g);
}

/// Nor does a datagram.
pub proof fn lemma_dgram_phase(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, ps: Seq<quic::datagram::SpecPlain>,
    e: Option<(u64, quic::datagram::SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        quic::api_spec::conn_step::conn_step_on_datagram(c0, c1, path, len, ps, e, now, rand),
    ensures
        !(c0.v_phase_spec() is Open) ==> !(c1.v_phase_spec() is Open),
{
    assert(c1.v_crypto_kept_g(c0, quic::crypto_count::plains_crypto(ps))) by {
        reveal(quic::api_spec::conn_step::conn_step_on_datagram);
    }
    lemma_g_phase(c1, c0, quic::crypto_count::plains_crypto(ps));
}

/// Nor do the pipeline's passes over an opened datagram.
#[verifier::spinoff_prover]
proof fn lemma_pipe_rx_phase(w: quic::api_spec::passes::PassCx, c0: SpecConn, c1: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat)
    requires
        quic::api_spec::p4d_pipe::pipe_receive_rx(w, c0, quic::protect::rfc_open_datagram(w.d, w.keys, w.largest), None, 0, c1, kp1, f1),
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        !(c0.v_phase_spec() is Open) ==> !(c1.v_phase_spec() is Open),
        c1.v_client_scid_spec() == c0.v_client_scid_spec(),
{
    hide(quic::protect::rfc_open_datagram);
    hide(quic::api_spec::p4d_pipe::pipe_receive_rx);
    quic::api_spec::passes::lemma_first_none(w.d, w.keys, w.largest);
    quic::api_spec::open_kinds::lemma_open_datagram_kinds(w.d, w.keys, w.largest);
    crate::qsg::pipe::lemma_pipe_grown(w, c0, quic::protect::rfc_open_datagram(w.d, w.keys, w.largest), None, 0, c1, kp1, f1);
}

/// Nor does the pipeline's step.
#[verifier::spinoff_prover]
pub proof fn lemma_pipe_phase(c0: SpecConn, keys: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, c1: SpecConn)
    requires
        quic::api_spec::pipe_step::pipe_receive_step(c0, keys, d, path, now, rand, c1),
        keys.len() == 3,
    ensures
        !(c0.v_phase_spec() is Open) ==> !(c1.v_phase_spec() is Open),
        c1.v_client_scid_spec() == c0.v_client_scid_spec(),
{
    hide(quic::protect::rfc_open_datagram);
    hide(quic::api_spec::p4d_pipe::pipe_receive_rx);
    reveal(quic::api_spec::pipe_step::pipe_receive_step);
    let (nn, kp1, f1) = choose|nn: SpecKeyPair, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat| #[trigger] quic::api_spec::p4d_pipe::pipe_receive_rx(
        quic::api_spec::pipe_step::pass_cx(c0, keys, nn, d, path, now, rand), c0, quic::api_spec::pipe_step::rx_of(c0, keys, d), None, 0, c1, kp1, f1);
    let w = quic::api_spec::pipe_step::pass_cx(c0, keys, nn, d, path, now, rand);
    lemma_pipe_rx_phase(w, c0, c1, kp1, f1);
}

/// The pipeline's step keeps the glue's parts and bounds TLS's input (D6): every level within `max` more than it may
/// hold, the loads within theirs, the events' load grown by at most the datagram's bytes.
pub proof fn lemma_rx_pipe(v0: SpecQuicServer, s1: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, max: nat)
    requires
        qsg_conn_ok(v0),
        conn_inv(v0.h3s.conn),
        kp_ok(v0),
        v0.keys.len() == 3,
        s1 == (SpecQuicServer { h3s: s1.h3s, kp: s1.kp, sec: s1.sec, failed_lh: s1.failed_lh, ..v0 }),
        h3s_step_receive_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, rand, s1.h3s, s1.kp,
            s1.failed_lh),
        dgram_g(d) <= max,
    ensures
        qsg_core_ok(s1),
        ended_hs(s1),
        held_ok_plus(s1.h3s.conn, max),
        v_loads_ok(s1.h3s.conn),
        ev_load(s1.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
        !(v0.h3s.conn.v_phase_spec() is Open) ==> !(s1.h3s.conn.v_phase_spec() is Open),
{
    reveal(h3s_step_receive_kp);
    let c0 = v0.h3s.conn;
    let c1 = s1.h3s.conn;
    lemma_pipe_step(c0, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, rand, c1, s1.kp, s1.failed_lh);
    if tls::server::spec_rank(v0.tls.hs.phase) > 1 && c0.v_phase_spec() is Open {
        // TLS gave no handshake secrets yet, so there are no Handshake keys.
        reveal(qsg_known_ok);
        reveal(super::out::qsg_out_open);
        reveal(qs_slots_ok);
    }
    lemma_core_kept_g(v0, s1, dgram_g(d));
    lemma_g_phase(c1, c0, dgram_g(d));
    lemma_ended_pipe(s1, v0, dgram_g(d));
    assert(v_loads_ok(c0)) by {
        assert forall|k: PacketKind| #[trigger] c0.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
            assert(c0.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
        }
    }
    lemma_loads_g(c1, c0, dgram_g(d));
    assert forall|k: PacketKind| #[trigger] c1.v_crypto_held(k) <= MAX_CRYPTO_BUFFER + max by {
        assert(c0.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
    }
}

/// `receive`'s ledger (ruling QSG-R2): the pipeline, TLS's step and the refeed (`x_rx`, at most `m <= d` bytes per
/// feed), the stash, and `settle`'s pump on the events held before plus what the pipeline's two passes queued.
pub proof fn lemma_ledger_receive(d: nat, m: nat, e: nat, n: nat)
    requires
        m <= d,
    ensures
        x_rx(d, m) + x_aead() + x_stash(d) + x_settle(e + 2 * d) <= x_qs_bytes(d + e, n),
{
    lemma_ledger_flight();
    lemma_cost_floor(0, d + e, n);
    tls::api::lemma_tls_cost_values();
    assert(tls::hs_exec::EV_CAP == 6);
    assert(tls::api::c_tls_byte() * (m + 1) == 0x200 * m + 0x200);
    assert(u_ev() == 0x30_0000 + 3 * k_h3s() + 0x2000);
    assert(x_apply(EV_CAP as nat, TLS_SEND_MAX as nat) == 0x107b719000);
    assert(x_apply(EV_CAP as nat, 0) == 0xbd19000);
    assert(x_feed(Level::Initial, m) == 0x1089c8b3c8 + 0x100800 * m);
    assert(x_feed(Level::Handshake, m) == 0x1a28b3c8 + 0x100800 * m);
    assert(x_feed(Level::OneRtt, m) == 0x1a28b3c8 + 0x100800 * m);
    assert(k_rx(d) == k_bytes(d) + 0x4_0000 * d + 1 + 13392);
    assert(x_rx(d, m) <= 0x10c5e18b58 + 0x280000 * d + 0x301800 * m + 0x1_0000);
    assert(x_aead() <= 0x300_0000);
    let l = e + 2 * d;
    assert((l + 1) * k_h3s() == 0x819000 * l + 0x819000);
    assert(x_settle(l) == 0x403aaf000 + 0x919000 * l);
}

/// `rx_step`'s outcome from `v0`: the pipeline to `s1`, then TLS's step to `v`.
#[verifier::opaque]
pub open spec fn rx_step_post(v0: SpecQuicServer, s1: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId,
    now: u64, r: SpecRand) -> bool {
    &&& rx_half(v0, s1, v, d, path, now, r)
    &&& v.stash == v0.stash
    &&& kp_ok(s1)
    &&& kp_step(s1, v)
    &&& ev_load(s1.h3s.conn) <= ev_load(v0.h3s.conn) + d.len()
    &&& ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + d.len()
    &&& qsg_keys_ok(v)
    &&& v == (SpecQuicServer {
        h3s: v.h3s,
        tls: v.tls,
        keys: v.keys, kp: v.kp, sec: v.sec,
        level: v.level,
        init_end: v.init_end,
        fed_i: v.fed_i,
        fed_h: v.fed_h,
        init_rx: v.init_rx,
        log: v.log,
        ..s1
    })
}

/// `maybe_refeed`'s outcome from `v0`: the refeed (`refed`) or nothing.
#[verifier::opaque]
pub open spec fn refeed_maybe(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    was: bool, refed: bool, s2b: SpecQuicServer) -> bool {
    &&& refed == (!was && v0.h3s.conn.v_live(PacketKind::OneRtt))
    &&& refed ==> refeed_post(v0, v, d, path, now, r, feed_max(d), s2b)
    &&& !refed ==> v == v0 && s2b == v0
}

/// `x_settle` grows with the events it pumps.
pub proof fn lemma_settle_mono(a: nat, c: nat)
    requires
        a <= c,
    ensures
        x_settle(a) <= x_settle(c),
{
    assert((a + 1) * k_h3s() <= (c + 1) * k_h3s()) by (nonlinear_arith)
        requires
            a <= c,
    ;
}

/// `rx_half` of the pipeline and TLS's step.
proof fn lemma_rx_half(v0: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand)
    requires
        rx_step_post(v0, s1, s2, d, path, now, r),
    ensures
        rx_half(v0, s1, s2, d, path, now, r),
        s2.stash == v0.stash,
        ev_load(s2.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
{
    reveal(rx_step_post);
}

/// `refed_half` of the refeed, and what `rx_post` says of `v` alone.
#[verifier::spinoff_prover]
proof fn lemma_refed_half(s2: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand)
    requires
        refeed_post(s2, v, d, path, now, r, feed_max(d), s2b),
    ensures
        refed_half(s2, s2b, v, d, path, now, r),
        v.stash == s2.stash,
        qsg_core_ok(v),
        kp_ok(v),
        ended_ok(s2) ==> ended_ok(v),
        v.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v.h3s.conn),
        v_loads_ok(v.h3s.conn),
        ev_load(v.h3s.conn) <= ev_load(s2.h3s.conn) + d.len(),
{
    hide(qsg_core_ok);
    reveal(refeed_post);
}

/// `refeed_maybe` that did.
proof fn lemma_maybe_refed(s2: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, was: bool,
    s2b: SpecQuicServer)
    requires
        refeed_maybe(s2, v, d, path, now, r, was, true, s2b),
    ensures
        !was,
        s2.v_conn_spec().v_live(PacketKind::OneRtt),
        refeed_post(s2, v, d, path, now, r, feed_max(d), s2b),
{
    reveal(refeed_maybe);
}

/// What `rx_post` says of `v` after a refeed, but for the length of its keys.
#[verifier::opaque]
spec fn refed_ends(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>) -> bool {
    &&& qsg_core_ok(v)
    &&& ended_ok(v)
    &&& kp_ok(v)
    &&& v.stash == v0.stash
    &&& v.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v.h3s.conn)
    &&& v_loads_ok(v.h3s.conn)
    &&& ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + 2 * d.len()
}

/// `refed_ends` from the steps.
proof fn lemma_refed_ends(v0: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>,
    path: PathId, now: u64, r: SpecRand)
    requires
        rx_step_post(v0, s1, s2, d, path, now, r),
        refeed_post(s2, v, d, path, now, r, feed_max(d), s2b),
        ended_ok(s2),
    ensures
        refed_ends(v0, v, d),
{
    lemma_rx_half(v0, s1, s2, d, path, now, r);
    lemma_refed_half(s2, s2b, v, d, path, now, r);
    reveal(refed_ends);
}

/// `rx_post` from its halves.
proof fn lemma_rx_joined(v0: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>,
    path: PathId, now: u64, r: SpecRand)
    requires
        !v0.v_conn_spec().v_live(PacketKind::OneRtt),
        s2.v_conn_spec().v_live(PacketKind::OneRtt),
        rx_half(v0, s1, s2, d, path, now, r),
        refed_half(s2, s2b, v, d, path, now, r),
        refed_ends(v0, v, d),
        mid_sound(s2),
        v.keys.len() == 3,
    ensures
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
{
    hide(qsg_core_ok);
    hide(rx_half);
    hide(refed_half);
    reveal(refed_ends);
    reveal(rx_post);
}

/// `lemma_rx_post` with the refeed (apart for rlimit).
proof fn lemma_rx_post_refed(v0: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>,
    path: PathId, now: u64, r: SpecRand)
    requires
        !v0.v_conn_spec().v_live(PacketKind::OneRtt),
        s2.v_conn_spec().v_live(PacketKind::OneRtt),
        rx_step_post(v0, s1, s2, d, path, now, r),
        ended_ok(s2),
        refeed_post(s2, v, d, path, now, r, feed_max(d), s2b),
        mid_sound(s2),
        v.keys.len() == 3,
    ensures
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
{
    lemma_refed_ends(v0, s1, s2, s2b, v, d, path, now, r);
    lemma_rx_half(v0, s1, s2, d, path, now, r);
    lemma_refed_half(s2, s2b, v, d, path, now, r);
    lemma_rx_joined(v0, s1, s2, s2b, v, d, path, now, r);
}

/// `lemma_rx_post` without the refeed.
proof fn lemma_rx_post_not(
    v0: SpecQuicServer,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    v: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    was: bool,
    refed: bool,
)
    requires
        !refed,
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        rx_step_post(v0, s1, s2, d, path, now, r),
        qsg_core_ok(s2),
        ended_ok(s2),
        refeed_maybe(s2, v, d, path, now, r, was, refed, s2b),
        v.keys.len() == 3,
    ensures
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
{
    hide(qsg_core_ok);
    reveal(rx_post);
    reveal(rx_step_post);
    reveal(refeed_maybe);
}

/// `rx_post` from its parts: the pipeline (`v0` to `s1`), TLS's step (`s1` to `s2`), and the refeed (`s2` to `v`
/// through `s2b`) when TLS completed on this datagram (`refed`).
pub proof fn lemma_rx_post(
    v0: SpecQuicServer,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    v: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    was: bool,
    refed: bool,
)
    requires
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        rx_step_post(v0, s1, s2, d, path, now, r),
        qsg_core_ok(s2),
        ended_ok(s2),
        refeed_maybe(s2, v, d, path, now, r, was, refed, s2b),
        refed ==> mid_sound(s2),
        v.keys.len() == 3,
    ensures
        rx_post(v0, v, d, path, now, r, s1, s2, s2b),
{
    if refed {
        lemma_maybe_refed(s2, v, d, path, now, r, was, s2b);
        lemma_rx_post_refed(v0, s1, s2, s2b, v, d, path, now, r);
    } else {
        lemma_rx_post_not(v0, s1, s2, s2b, v, d, path, now, r, was, refed);
    }
}

/// `qs_ensures_refeed` over the connections alone: `cb` after the pipeline took at most `dgram_g(d)` more CRYPTO bytes than
/// `c0`, then `c` after the 1-RTT feed of at most `max` (apart from the steps' relations, for rlimit).
proof fn lemma_refeed_conn(v0: SpecQuicServer, cb: SpecConn, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64,
    r: SpecRand, max: nat)
    requires
        conn_inv(v0.h3s.conn),
        conn_inv(v.h3s.conn),
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        v0.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v0.h3s.conn),
        v_loads_ok(v0.h3s.conn),
        cb.v_crypto_kept_g(v0.h3s.conn, dgram_g(d)),
        dgram_g(d) <= max,
        ev_load(cb) <= ev_load(v0.h3s.conn) + d.len(),
        v_fed_kept(v.h3s.conn, cb),
        v.h3s.conn.v_phase_spec() is Open && cb.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER + max
            ==> v.h3s.conn.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER,
    ensures
        qs_ensures_refeed(v0, v, d, path, now, r, max),
        ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
{
    let c0 = v0.h3s.conn;
    let c = v.h3s.conn;
    let g = dgram_g(d);
    lemma_loads_g(cb, c0, g);
    lemma_kept_g_elim(cb, c0, g);
    lemma_ev_fed(c, cb);
    assert(v_loads_ok(c)) by {
        assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
            assert(cb.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
        }
    }
    if c.v_phase_spec() is Open {
        assert(c0.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER);
        assert(cb.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER + max);
        assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, k) by {
            if !(k is OneRtt) {
                assert(!c.v_live(k));
            }
        }
        lemma_held_ok_of(c);
    }
}

/// What `lemma_refeed_end` uses of the 1-RTT feed.
proof fn lemma_refeed_feed(s2b: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat, ok: bool,
    w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        v_fed_kept(v.h3s.conn, s2b.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open && s2b.h3s.conn.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER + max
            ==> v.h3s.conn.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER,
        v.keys[2] == s2b.keys[2],
{
}

/// What `lemma_refeed_end` uses of the pipeline's step.
proof fn lemma_refeed_opened(v0: SpecQuicServer, s2b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand)
    requires
        h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh),
    ensures
        s2b.h3s.conn.v_crypto_kept_g(v0.h3s.conn, dgram_g(d)),
        ev_load(s2b.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
{
    reveal(h3s_step_refeed_kp);
    lemma_refeed_pipe(v0.h3s.conn, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s.conn, s2b.kp,
        s2b.failed_lh);
}

/// `lemma_refeed_end` less the frame. No `hide` in these lemmas: its fuel axiom alone ran this proof past the rlimit; each
/// lemma opens one step instead.
#[verifier::spinoff_prover]
proof fn lemma_refeed_num(v0: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId,
    now: u64, r: SpecRand, max: nat, ok: bool, w: SpecQuicServer, wb: Seq<u8>)
    requires
        conn_inv(v0.h3s.conn),
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        dgram_g(d) <= max,
        v0.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v0.h3s.conn),
        v_loads_ok(v0.h3s.conn),
        h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb),
        conn_inv(v.h3s.conn),
    ensures
        qs_ensures_refeed(v0, v, d, path, now, r, max),
        ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
{
    let cb = s2b.h3s.conn;
    lemma_refeed_opened(v0, s2b, d, path, now, r);
    lemma_refeed_feed(s2b, v, now, r, max, ok, w, wb);
    lemma_refeed_conn(v0, cb, v, d, path, now, r, max);
}

/// `refeed`'s outcome from the pipeline's step and the feed's (split out of `refeed` for rlimit).
#[verifier::spinoff_prover]
proof fn lemma_refeed_end(v0: SpecQuicServer, s2b: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId,
    now: u64, r: SpecRand, max: nat, ok: bool, w: SpecQuicServer, wb: Seq<u8>)
    requires
        conn_inv(v0.h3s.conn),
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        max <= MAX_FEED,
        dgram_g(d) <= max,
        v0.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v0.h3s.conn),
        v_loads_ok(v0.h3s.conn),
        h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        // `lemma_refeed_pipe`'s, of the same step
        s2b.h3s.conn.v_crypto_kept_g(v0.h3s.conn, dgram_g(d)),
        ev_load(s2b.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
        s2b.sec == sec_after(v0.kp, s2b.kp, v0.sec),
        s2b == (SpecQuicServer { h3s: s2b.h3s, kp: s2b.kp, sec: s2b.sec, failed_lh: s2b.failed_lh, log: s2b.log, ..v0 }),
        rx_logged(v0, s2b, d),
        only_app(v0.log, s2b.log),
        crate::api_spec::qs_taken::one_got(v0.log, s2b.log),
        s2b.h3s.conn == v0.h3s.conn ==> s2b.log == v0.log,
        conn_moved(v0.h3s.conn, s2b.h3s.conn, v0.log, s2b.log, path),
        kp_ok(s2b),
        kp_step(s2b, v),
        crate::api_spec::tls_broke::tls_told(s2b, v),
        ended_ok(v0) ==> ended_ok(v),
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb),
        qsg_core_ok(v),
        v == (SpecQuicServer {
            h3s: v.h3s,
            tls: v.tls,
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            fed_i: v.fed_i,
            fed_h: v.fed_h,
            init_rx: v.init_rx,
            log: v.log,
            ..s2b
        }),
        conn_inv(v.h3s.conn),
        conn_inv(s2b.h3s.conn),
    ensures
        refeed_post(v0, v, d, path, now, r, max, s2b),
{
    lemma_refeed_num(v0, s2b, v, d, path, now, r, max, ok, w, wb);
    lemma_kp_step_glue(s2b, v);
    reveal(refeed_post);
}

/// The pipeline's half of the refeed, from `v0` to `s`.
#[verifier::opaque]
pub open spec fn refed(v0: SpecQuicServer, s: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>) -> bool {
    &&& s == (SpecQuicServer { h3s: s.h3s, kp: s.kp, sec: s.sec, failed_lh: s.failed_lh, log: s.log, ..v0 })
    &&& s.sec == sec_after(v0.kp, s.kp, v0.sec)
    &&& h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, rand, s.h3s, s.kp, s.failed_lh)
    &&& s.h3s.conn.v_crypto_kept_g(v0.h3s.conn, dgram_g(d))
    &&& ev_load(s.h3s.conn) <= ev_load(v0.h3s.conn) + d.len()
    &&& !(v0.h3s.conn.v_phase_spec() is Open) ==> !(s.h3s.conn.v_phase_spec() is Open)
    &&& qsg_core_ok(s)
    &&& kp_ok(s)
    &&& rx_logged(v0, s, d)
    &&& conn_moved(v0.h3s.conn, s.h3s.conn, v0.log, s.log, path)
    &&& only_app(v0.log, s.log)
    &&& crate::api_spec::qs_taken::one_got(v0.log, s.log)
    &&& s.h3s.conn == v0.h3s.conn ==> s.log == v0.log
    &&& s.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(s.log)
}

/// The refeed's pipeline step from `v0` to `m`, taken with the next pair `nv`: the glue's state with the log it leaves.
#[verifier::spinoff_prover]
proof fn lemma_refeed_logged(v0: SpecQuicServer, m: SpecQuicServer, nv: quic::aead::SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    -> (l: Seq<TlsCall>)
    requires
        qsg_core_ok(v0),
        kp_ok(v0),
        conn_inv(v0.h3s.conn),
        v0.keys.len() == 3,
        m == (SpecQuicServer { h3s: m.h3s, kp: m.kp, sec: m.sec, failed_lh: m.failed_lh, ..v0 }),
        m.kp matches Some(k) ==> quic::api_spec::p4d::kp_inv(k),
        m.sec == sec_after(v0.kp, m.kp, v0.sec),
        v0.kp is Some ==> nv == qs_nn(v0),
        h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, nv, d, path, now, rand, m.h3s, m.kp, m.failed_lh),
        crate::api_spec::qs_ran::tp_logged(v0.h3s.conn, v0.log),
    ensures
        h3s_step_refeed_kp(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, rand, m.h3s, m.kp, m.failed_lh),
        m.h3s.conn.v_crypto_kept_g(v0.h3s.conn, dgram_g(d)),
        ev_load(m.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
        !(v0.h3s.conn.v_phase_spec() is Open) ==> !(m.h3s.conn.v_phase_spec() is Open),
        ({
            let s = SpecQuicServer { log: l, ..m };
            qsg_core_ok(s) && kp_ok(s) && rx_logged(v0, s, d)
        }),
        conn_moved(v0.h3s.conn, m.h3s.conn, v0.log, l, path),
        only_app(v0.log, l),
        crate::api_spec::qs_taken::one_got(v0.log, l),
        m.h3s.conn == v0.h3s.conn ==> l == v0.log,
        m.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(l),
{
    hide(conn_inv);
    let (c0, cb) = (v0.h3s.conn, m.h3s.conn);
    if v0.kp is None {
        lemma_refeed_nn(v0.h3s, v0.keys, v0.failed_lh, nv, qs_nn(v0), d, path, now, rand, m.h3s, m.kp, m.failed_lh);
    }
    assert(refeed_kp_step(c0, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, rand, cb, m.kp, m.failed_lh)) by {
        reveal(h3s_step_refeed_kp);
    }
    lemma_refeed_pipe(c0, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, rand, cb, m.kp, m.failed_lh);
    lemma_g_phase(cb, c0, dgram_g(d));
    lemma_refeed_ok(v0, m, qs_nn(v0), d, path, now, rand);
    lemma_core_kept_g(v0, m, dgram_g(d));
    let l = lemma_refeed_log(v0, qs_nn(v0), d, path, now, rand, m);
    crate::resets::lemma_drained_refeed_rx(v0, d, path, now, rand, m);
    lemma_logged(v0, m, SpecQuicServer { log: l, ..m }, d);
    assert(m.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(l)) by {
        reveal(super::logrx::logs);
        reveal(crate::api_spec::qs_link::taken_same);
    }
    l
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// The datagram's 1-RTT packet again under the keys TLS just installed: the pipeline's half of `refeed`.
    #[verifier::spinoff_prover]
    fn refeed_rx(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            kp_ok(old(self).view()),
            opt_kp_wf(old(self).kp),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            old(b).n() >= k_rx(d@.len() as nat),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(final(self).kp),
            refed(old(self).view(), final(self).view(), d@, path, now, r.refeed@),
            old(b).n() - final(b).n() <= k_rx(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len() as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            // FLOOR-R3: room for the datagram's CRYPTO bytes (vacuous unless open).
            if v0.h3s.conn.v_phase_spec() is Open {
                lemma_v_room_held_ok(v0.h3s.conn);
            }
        }
        let p0 = self.kp_phase();
        let mut nn = self.next_pair(Tracked(b));
        self.s.refeed_kp(d, path, now, &r.refeed, &self.keys, &mut self.kp, &mut self.failed_lh, &nn, Tracked(b));
        let ghost nv = nn@;
        nn.wipe();
        assert(nn@.rx.key == zeroed(16) && nn@.tx.key == zeroed(16));
        self.advance_sec(p0, Ghost(v0.kp), Tracked(b));
        let ghost m = self.view();
        proof {
            if let Some(k) = &self.kp {
                k.lemma_wf();
            }
        }
        proof {
            self.tls.lemma_wf();
            super::logrx::lemma_tp_logged(v0);
        }
        let ghost l = lemma_refeed_logged(v0, m, nv, d@, path, now, r.refeed@);
        self.log = Ghost(l);
        proof {
            reveal(refed);
        }
    }

    /// `refeed_rx`, then the 1-RTT CRYPTO bytes it added, to TLS (legacy `refeed_b`). Any such byte is
    /// unexpected_message, a close TLS requires at once.
    #[verifier::spinoff_prover]
    fn refeed_pipe(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            kp_ok(old(self).view()),
            opt_kp_wf(old(self).kp),
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            old(b).n() >= k_rx(d@.len() as nat),
        ensures
            now <= final(self).view().h3s.conn.now,
            final(self).s.wf(),
            opt_kp_wf(final(self).kp),
            kp_ok(final(self).view()),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            final(self).view() == (SpecQuicServer {
                h3s: final(self).view().h3s,
                kp: final(self).view().kp,
                sec: final(self).view().sec,
                failed_lh: final(self).view().failed_lh,
                log: final(self).view().log,
                ..old(self).view()
            }),
            rx_logged(old(self).view(), final(self).view(), d@),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(final(self).view().log),
            only_app(old(self).view().log, final(self).view().log),
            conn_moved(old(self).view().h3s.conn, final(self).view().h3s.conn, old(self).view().log, final(self).view().log, path),
            crate::api_spec::qs_taken::one_got(old(self).view().log, final(self).view().log),

            final(self).view().h3s.conn == old(self).view().h3s.conn ==> final(self).view().log == old(self).view().log,
            h3s_step_refeed_kp(old(self).view().h3s, old(self).view().keys, old(self).view().kp, old(self).view().failed_lh,
                qs_nn(old(self).view()), d@, path, now, r.refeed@, final(self).view().h3s, final(self).view().kp,
                final(self).view().failed_lh),
            final(self).view().sec == sec_after(old(self).view().kp, final(self).view().kp, old(self).view().sec),
            final(self).view().h3s.conn.v_crypto_kept_g(old(self).view().h3s.conn, dgram_g(d@)),
            ev_load(final(self).view().h3s.conn) <= ev_load(old(self).view().h3s.conn) + d@.len(),
            qsg_core_ok(final(self).view()),
            ended_ok(old(self).view()) ==> ended_ok(final(self).view()),
            old(b).n() - final(b).n() <= k_rx(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len() as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_h3s_cost_values();
        }
        self.refeed_rx(d, path, now, r, Tracked(b));
        let ghost s2b = self.view();
        proof {
            reveal(refed);
            crate::shut::lemma_refeed_clock(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d@, path, now, r.refeed@, s2b.h3s, s2b.kp, s2b.failed_lh);
            if ended_ok(v0) {
                lemma_ended_pipe(s2b, v0, dgram_g(d@));
            }
        }
    }

    /// The datagram's 1-RTT packet again under the keys TLS just installed, then the 1-RTT CRYPTO bytes it added, to
    /// TLS (legacy `refeed_b`). Any such byte is unexpected_message, a close TLS requires at once.
    #[verifier::spinoff_prover]
    pub(super) fn refeed(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, max: usize, Tracked(b): Tracked<&mut Budget>) -> (open: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            kp_ok(old(self).view()),
            opt_kp_wf(old(self).kp),
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            max <= MAX_FEED,
            dgram_g(d@) <= max,
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            v_loads_ok(old(self).view().h3s.conn),
            old(b).n() >= x_refeed(d@.len() as nat, max as nat),
        ensures
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            exists|s2b: SpecQuicServer| #[trigger]
                refeed_post(old(self).view(), final(self).view(), d@, path, now, qs_rand(*r), max as nat, s2b)
                    // whether the pipeline left the connection open; then it refused nothing
                    && open == (s2b.h3s.conn.v_phase_spec() is Open) && (open ==> crate::api_spec::qs_link::none_refused(s2b.log)),
            kp_ok(final(self).view()),
            old(b).n() - final(b).n() <= x_refeed(d@.len() as nat, max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len() as nat) + m_feed(),
    {
        hide(qs_ensures_feed);
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
        }
        self.refeed_pipe(d, path, now, r, Tracked(b));
        let ghost s2b = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ph = self.s.phase(Tracked(b));
        let open = matches!(ph, Phase::Open);
        proof {
            assert(self.view() == s2b);
            self.s.lemma_wf();
        }
        let (ok, Ghost(wx)) = self.feed(Level::OneRtt, now, r, true, max, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_refeed_end(v0, s2b, self.view(), d@, path, now, qs_rand(*r), max as nat, ok, wx.0, wx.1);
        }
        open
    }

    /// The pipeline under the keys held (`H3ServerApi::receive`): only the connection moves.
    #[verifier::spinoff_prover]
    fn rx_pipe(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= k_rx(d@.len() as nat),
        ensures
            now <= final(self).view().h3s.conn.now,
            final(self).s.wf(),
            opt_kp_wf(final(self).kp),
            kp_ok(final(self).view()),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                h3s: final(self).view().h3s,
                kp: final(self).view().kp,
                sec: final(self).view().sec,
                failed_lh: final(self).view().failed_lh,
                log: final(self).view().log,
                ..old(self).view()
            }),
            rx_logged(old(self).view(), final(self).view(), d@),
            crate::api_spec::qs_ran::conn_moved(old(self).view().h3s.conn, final(self).view().h3s.conn, old(self).view().log, final(self).view().log, path),
            young_first(old(self).view(), final(self).view()),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(final(self).view().log),
            crate::api_spec::qs_drops::rx_placed(old(self).view(), final(self).view(), d@, path, now, r.conn@),
            h3s_step_receive_kp(old(self).view().h3s, old(self).view().keys, old(self).view().kp, old(self).view().failed_lh,
                qs_nn(old(self).view()), d@, path, now, r.conn@, final(self).view().h3s, final(self).view().kp,
                final(self).view().failed_lh),
            final(self).view().sec == sec_after(old(self).view().kp, final(self).view().kp, old(self).view().sec),
            qsg_core_ok(final(self).view()),
            ended_hs(final(self).view()),
            final(self).view().keys.len() == 3,
            held_ok_plus(final(self).view().h3s.conn, feed_max(d@)),
            v_loads_ok(final(self).view().h3s.conn),
            ev_load(final(self).view().h3s.conn) <= ev_load(old(self).view().h3s.conn) + d@.len(),
            old(b).n() - final(b).n() <= k_rx(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len() as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            // FLOOR-R3: `qs_inv` holds each level within `MAX_CRYPTO_BUFFER`, so a datagram has room.
            lemma_v_room_held_ok(v0.h3s.conn);
        }
        let p0 = self.kp_phase();
        let mut nn = self.next_pair(Tracked(b));
        self.s.receive_kp(d, path, now, &r.conn, &self.keys, &mut self.kp, &mut self.failed_lh, &nn, Tracked(b));
        let ghost nv = nn@;
        nn.wipe();
        assert(nn@.rx.key == zeroed(16) && nn@.tx.key == zeroed(16));
        self.advance_sec(p0, Ghost(v0.kp), Tracked(b));
        proof {
            self.s.lemma_wf();
            let v = self.view();
            if let Some(k) = &self.kp {
                k.lemma_wf();
            }
            if v0.kp is None {
                lemma_receive_nn(v0.h3s, v0.keys, v0.failed_lh, nv, qs_nn(v0), d@, path, now, r.conn@, v.h3s, v.kp,
                    v.failed_lh);
            }
            lemma_rx_pipe(v0, v, d@, path, now, r.conn@, feed_max(d@));
            super::rans::lemma_young_first(v0, v, d@, path, now, r.conn@);
            crate::shut::lemma_shut_pipe(v0.h3s, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d@, path, now, r.conn@, v.h3s, v.kp, v.failed_lh);
            lemma_receive_ok(v0, v, qs_nn(v0), d@, path, now, r.conn@);
        }
        let ghost m = self.view();
        proof {
            self.tls.lemma_wf();
            super::logrx::lemma_tp_logged(v0);
        }
        let ghost l = lemma_receive_log(v0, qs_nn(v0), d@, path, now, r.conn@, m);
        self.log = Ghost(l);
        proof {
            lemma_logged(v0, m, self.view(), d@);
            reveal(ended_hs);
            reveal(super::logrx::logs);
            reveal(crate::api_spec::qs_link::taken_same);
        }
    }

    /// The refeed when TLS completed on this datagram (`was`: 1-RTT was complete before it), else nothing.
    #[verifier::spinoff_prover]
    fn maybe_refeed(&mut self, was: bool, d: &[u8], path: PathId, now: u64, r: &Rand, max: usize,
        Tracked(b): Tracked<&mut Budget>) -> (res: (bool, bool, Ghost<SpecQuicServer>))
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            kp_ok(old(self).view()),
            opt_kp_wf(old(self).kp),
            max <= MAX_FEED,
            max == feed_max(d@),
            dgram_g(d@) <= max,
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            v_loads_ok(old(self).view().h3s.conn),
            old(b).n() >= 2 * k_h3s() + x_refeed(d@.len() as nat, max as nat),
        ensures
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            refeed_maybe(old(self).view(), final(self).view(), d@, path, now, qs_rand(*r), was, res.0, res.2@),
            res.0 == (!was && old(self).view().h3s.conn.v_live(PacketKind::OneRtt)),
            // the refeed's pipeline ended an open connection
            res.1 == (res.0 && old(self).view().h3s.conn.v_phase_spec() is Open && !(res.2@.h3s.conn.v_phase_spec() is Open)),
            res.0 && res.2@.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_link::none_refused(res.2@.log),
            kp_ok(final(self).view()),
            old(b).n() - final(b).n() <= 2 * k_h3s() + x_refeed(d@.len() as nat, max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len() as nat) + m_feed(),
    {
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let refed = !was && self.s.is_live(PacketKind::OneRtt, Tracked(b));
        let ghost v0 = self.view();
        let ghost mut s2b = v0;
        let mut shut = false;
        if refed {
            let ph = self.s.phase(Tracked(b));
            let open0 = matches!(ph, Phase::Open);
            proof {
                assert(self.view() == v0);
                self.s.lemma_wf();
            }
            let open2 = self.refeed(d, path, now, r, max, Tracked(b));
            shut = open0 && !open2;
            proof {
                let v = self.view();
                s2b = choose|w: SpecQuicServer| #[trigger] refeed_post(v0, v, d@, path, now, qs_rand(*r), max as nat, w)
                    && open2 == (w.h3s.conn.v_phase_spec() is Open) && (open2 ==> crate::api_spec::qs_link::none_refused(w.log));
                assert(kp_ok(v));
            }
        } else {
            assert(kp_ok(self.view()));
        }
        proof {
            reveal(refeed_maybe);
        }
        (refed, shut, Ghost(s2b))
    }

    /// The pipeline, then TLS's step on at most `feed_max(d)` bytes per level.
    #[verifier::spinoff_prover]
    fn rx_step(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        usize,
        bool,
        Ghost<SpecQuicServer>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= k_h3s() + k_rx(d@.len() as nat) + x_tls_step(feed_max(d@)),
        ensures
            now <= final(self).view().h3s.conn.now,
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            res.0 == feed_max(d@),
            res.0 <= MAX_FEED,
            dgram_g(d@) <= res.0,
            rx_step_post(old(self).view(), res.2@, final(self).view(), d@, path, now, qs_rand(*r)),
            // whether the pipeline left the connection open; then it refused nothing
            res.1 == (res.2@.h3s.conn.v_phase_spec() is Open),
            res.1 ==> crate::api_spec::qs_link::none_refused(res.2@.log),
            qsg_core_ok(final(self).view()),
            qsg_keys_ok(final(self).view()),
            ended_ok(final(self).view()),
            opt_kp_wf(final(self).kp),
            kp_ok(final(self).view()),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(final(self).view().h3s.conn),
            v_loads_ok(final(self).view().h3s.conn),
            old(b).n() - final(b).n() <= k_h3s() + k_rx(d@.len() as nat) + x_tls_step(feed_max(d@)),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len() as nat) + 2 * m_feed() + m_h3s_close(0),
    {
        self.rx_pipe(d, path, now, r, Tracked(b));
        let max = if d.len() <= MAX_FEED {
            d.len()
        } else {
            MAX_FEED
        };
        let ghost s1 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ph = self.s.phase(Tracked(b));
        let open = matches!(ph, Phase::Open);
        proof {
            assert(self.view() == s1);
            self.s.lemma_wf();
        }
        self.tls_step(now, r, max, Tracked(b));
        proof {
            lemma_kp_step_glue(s1, self.view());
            lemma_ev_fed(self.view().h3s.conn, s1.h3s.conn);
            reveal(rx_step_post);
        }
        (max, open, Ghost(s1))
    }

    /// The glue's invariant holds between the two passes too, but for the integrity limit.
    proof fn lemma_mid_sound(&self)
        requires
            self.s.wf(),
            self.tls.wf(),
            opt_kp_wf(self.kp),
            stash_wf(self.stash),
            qsg_core_ok(self.view()),
            qsg_keys_ok(self.view()),
            ended_ok(self.view()),
            kp_ok(self.view()),
            self.view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(self.view().h3s.conn),
        ensures
            mid_sound(self.view()),
    {
        let v = self.view();
        reveal(mid_sound);
        if v.v_conn_spec().v_phase_spec() is Open && !rx_over(v.kp, v.failed_lh) {
            self.s.lemma_wf();
            self.lemma_held_wf();
            assert(crate::api_spec::qs_link::rx_pkts(v.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(v.log)) by {
                reveal(crate::api_spec::qs_link::taken_same);
            }
            reveal(sound_here);
        }
    }

    /// The pipeline, TLS's step, and the refeed once TLS completed on this datagram (`rx_post`).
    #[verifier::spinoff_prover]
    fn receive_tls(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res:
        (bool, Ghost<(SpecQuicServer, SpecQuicServer, SpecQuicServer)>))
        requires
            old(self).wf(),
            old(b).n() >= x_rx(d@.len() as nat, feed_max(d@)),
        ensures
            opt_kp_wf(final(self).kp),
            kp_ok(final(self).view()),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            rx_post(old(self).view(), final(self).view(), d@, path, now, qs_rand(*r), res.1@.0, res.1@.1, res.1@.2),
            pipes_said(old(self).view(), res.1@.0, res.1@.1, res.1@.2, res.0),
            old(b).n() - final(b).n() <= x_rx(d@.len() as nat, feed_max(d@)),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + 2 * m_h3s_receive(d@.len() as nat) + 3 * m_feed() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let was = self.s.is_live(PacketKind::OneRtt, Tracked(b));
        proof {
            self.s.lemma_wf();
        }
        let ph = self.s.phase(Tracked(b));
        let open0 = matches!(ph, Phase::Open);
        proof {
            assert(self.view() == v0);
        }
        let (max, open1, Ghost(s1)) = self.rx_step(d, path, now, r, Tracked(b));
        let ghost s2 = self.view();
        proof {
            self.lemma_mid_sound();
        }
        let (refed, shut2, Ghost(s2b)) = self.maybe_refeed(was, d, path, now, r, max, Tracked(b));
        let shut = (open0 && !open1) || shut2;
        proof {
            assert(self.view().keys.len() == 3);
            lemma_rx_post(v0, s1, s2, s2b, self.view(), d@, path, now, qs_rand(*r), was, refed);
            reveal(pipes_said);
        }
        (shut, Ghost((s1, s2, s2b)))
    }

    /// How far the client's handshake bytes received reach, by level.
    fn crypto_ends(&self, Tracked(b): Tracked<&mut Budget>) -> (r: (u64, u64))
        requires
            self.s.wf(),
            old(b).n() >= 2 * k_h3s(),
        ensures
            r.0 == self.view().v_conn_spec().v_crypto_end_spec(PacketKind::Initial),
            r.1 == self.view().v_conn_spec().v_crypto_end_spec(PacketKind::Handshake),
            old(b).n() - final(b).n() <= 2 * k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        (self.s.crypto_end(PacketKind::Initial, Tracked(b)), self.s.crypto_end(PacketKind::Handshake, Tracked(b)))
    }

    /// D13: unread CRYPTO bytes at a level TLS reads (`v_crypto_pending_spec`).
    fn crypto_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.s.wf(),
            old(b).n() >= 3 * k_h3s(),
        ensures
            r == self.view().v_crypto_pending_spec(),
            old(b).n() - final(b).n() <= 3 * k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        (matches!(self.level, Level::Initial) && self.s.crypto_unread(PacketKind::Initial, Tracked(b)) > 0)
            || (!matches!(self.level, Level::OneRtt) && self.s.crypto_unread(PacketKind::Handshake, Tracked(b)) > 0)
            || self.s.crypto_unread(PacketKind::OneRtt, Tracked(b)) > 0
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
    //# Endpoints in either role MUST NOT decrypt 1-RTT packets from
    //# their peer prior to completing the handshake.
    /// D13's stash: a datagram that leaves CRYPTO bytes TLS will read while the handshake is incomplete is kept (its
    /// 1-RTT packets had no keys yet) if it came on a path of the connection's, for `pump_backlog` to refeed once TLS
    /// completes. `ends`: how far the client's handshake bytes reached before it, by level; one that brought none further leaves the
    /// datagram kept before it (`stash_after`).
    #[verifier::spinoff_prover]
    fn stash_keep(&mut self, d: &[u8], path: PathId, ends: (u64, u64), spare: bool, Ghost(v0): Ghost<SpecQuicServer>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            stash_wf(old(self).stash),
            old(self).view().stash == v0.stash,
            ends.0 == v0.v_conn_spec().v_crypto_end_spec(PacketKind::Initial),
            ends.1 == v0.v_conn_spec().v_crypto_end_spec(PacketKind::Handshake),
            old(b).n() >= x_stash(d@.len() as nat) - 2 * k_h3s(),
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).keys == old(self).keys,
            final(self).kp == old(self).kp,
            stash_wf(final(self).stash),
            final(self).view() == (SpecQuicServer { stash: final(self).view().stash, ..old(self).view() }),
            !spare ==> final(self).view().stash == stash_after(v0, old(self).view(), d@, path),
            spare ==> final(self).view().stash is None,
            old(b).n() - final(b).n() <= x_stash(d@.len() as nat) - 2 * k_h3s(),
            final(b).asked() <= old(b).asked() + d@.len(),
    {
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            tls::ask::lemma_octets(d@.len());
        }
        if spare {
            // The datagram kept before drops here: one allocation (ruling QSG-R7).
            tick(Tracked(b), 1);
            self.stash = None;
            return ;
        }
        let live1 = self.s.is_live(PacketKind::OneRtt, Tracked(b));
        let ph = self.s.phase(Tracked(b));
        let waits = !live1 && matches!(ph, Phase::Open) && self.crypto_pending(Tracked(b));
        if waits && self.stash.is_some() {
            let now = self.crypto_ends(Tracked(b));
            if now.0 <= ends.0 && now.1 <= ends.1 {
                return ;
            }
        }
        let keep = waits && d.len() <= MAX_UDP_PAYLOAD && self.s.has_path(path, Tracked(b));
        // The datagram this one replaces drops here: one allocation (ruling QSG-R7).
        tick(Tracked(b), 1);
        if keep {
            // The buffer: its allocation and its `d` zero-filled bytes, then the copy.
            let mut v: CapVec<u8> = CapVec::with_slots_b(d.len(), Tracked(b));
            let _ = v.push_slice_b(d, Tracked(b));
            proof {
                assert(v@ =~= d@);
            }
            self.stash = Some((v, path));
        } else {
            self.stash = None;
        }
    }

    /// `receive` before `settle`: TLS's and the refeed's steps (`v3`), the AEAD limit's close (`v3c`) and the stash.
    #[verifier::spinoff_prover]
    fn receive_kept(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, spare: bool, Tracked(b): Tracked<&mut Budget>) -> (res:
        (bool, Ghost<((SpecQuicServer, SpecQuicServer, SpecQuicServer), SpecQuicServer, SpecQuicServer)>))
        requires
            old(self).wf(),
            old(b).n() >= x_rx(d@.len() as nat, feed_max(d@)) + x_aead() + x_stash(d@.len() as nat),
        ensures
            final(self).s.wf(),
            final(self).tls.wf(),
            stash_wf(final(self).stash),
            qsg_core_ok(final(self).view()),
            ended_ok(final(self).view()),
            final(self).view().keys.len() == 3,
            opt_kp_wf(final(self).kp),
            kp_pre(final(self).view()),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(final(self).view().h3s.conn),
            v_loads_ok(final(self).view().h3s.conn),
            qs_events(final(self).view()) <= qs_events(old(self).view()) + 2 * d@.len(),
            rx_kept(old(self).view(), final(self).view(), d@, path, now, qs_rand(*r), res.1@.0, res.1@.1, res.1@.2, spare),
            pipes_said(old(self).view(), res.1@.0.0, res.1@.0.1, res.1@.0.2, res.0),
            old(b).n() - final(b).n() <= x_rx(d@.len() as nat, feed_max(d@)) + x_aead() + x_stash(d@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + 2 * m_h3s_receive(d@.len() as nat) + 3 * m_feed() + 2 * m_h3s_close(0) + d@.len(),
    {
        hide(h3s_held_ok);
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
        }
        let ends = self.crypto_ends(Tracked(b));
        let (shut, Ghost(mid)) = self.receive_tls(d, path, now, r, Tracked(b));
        let ghost v3 = self.view();
        proof {
            lemma_rx_post_ok(v0, v3, d@, path, now, qs_rand(*r), mid.0, mid.1, mid.2);
        }
        self.aead_close(now, Tracked(b));
        let ghost v3c = self.view();
        proof {
            self.s.lemma_wf();
        }
        self.stash_keep(d, path, ends, spare, Ghost(v0), Tracked(b));
        proof {
            lemma_kept_end(v0, v3, v3c, self.view(), d@, path, now, qs_rand(*r), mid.0, mid.1, mid.2, spare);
        }
        (shut, Ghost((mid, v3, v3c)))
    }

    /// A datagram routed to this connection (`QuicServerApi::receive`).
    #[verifier::spinoff_prover]
    pub fn receive(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, spare: bool, Tracked(b): Tracked<&mut Budget>) -> (out:
        (CapVec<AppEvent>, bool))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(d@.len() + qs_events(old(self).view()), old(self).mem_len()),
        ensures
            final(self).wf(),
            out.0.wf(),
            out.0.cap() <= qs_ev_cap(),
            receive_step(old(self).view(), d@, path, now, qs_rand(*r), final(self).view(), out.0@),
            crate::told_marks::shut_said(old(self).view().log, final(self).view().log, old(self).view().h3s.conn,
                final(self).view().h3s.conn, out.1),
            !spare ==> crate::api_spec::qs_step::stash_kept(old(self).view(), d@, path, now, qs_rand(*r), final(self).view(), out.0@),
            spare ==> final(self).view().stash is None,
            old(b).n() - final(b).n() <= x_qs_bytes(d@.len() + qs_events(old(self).view()), old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len() as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            self.lemma_timer();
            lemma_receive_asks(d@.len() as nat);
            lemma_ledger_receive(d@.len() as nat, feed_max(d@), qs_events(v0), self.mem_len());
        }
        let (shut, Ghost(g)) = self.receive_kept(d, path, now, r, spare, Tracked(b));
        let ghost v4 = self.view();
        proof {
            lemma_settle_mono(qs_events(v4), qs_events(v0) + 2 * d@.len());
        }
        let ghost asked_mid = b.asked();
        let ev = self.settle(Tracked(b));
        // the bound, said before the proofs below add their facts (the rlimit)
        assert(sized() && S::capped() ==> b.asked() <= old(b).asked() + m_receive(d@.len() as nat)) by {
            if sized() && S::capped() {
                assert(b.asked() <= asked_mid + m_h3s_pump() + m_h3s_small());
            }
        }
        proof {
            self.s.lemma_wf();
            self.lemma_unbroken();
            self.lemma_credit();
            lemma_received(v0, d@, path, now, qs_rand(*r), self.view(), ev@, g.0, g.1, g.2, v4, spare);
            reveal(pipes_said);
            crate::told_marks::lemma_receive_shut_said(v0, d@, path, now, qs_rand(*r), self.view(), ev@, g.0.0, g.0.1, g.0.2, g.1,
                g.2, shut);
        }
        (ev, shut)
    }
}

} // verus!

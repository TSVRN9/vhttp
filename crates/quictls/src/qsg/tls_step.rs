//! TLS's step after a datagram (legacy `tls_step_b`): §4.1.3's check on Initial data past TLS's level
//! (`superseded`), then the CRYPTO bytes of each level TLS still reads, to TLS (`feed`), then the key sync.
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_heard::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::tls_broke::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_conn_only;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use quic::conn::{cids_kept, conn_cids_by, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::{h3s_moved, qs_rand_cids};

use super::apply::*;
use super::cost::*;
use super::events::*;
use super::feed::*;
use super::inv::*;
#[cfg(verus_keep_ghost)]
use super::keys::x_sync;
use super::*;
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::qs_refused::{initial_trace, rfc_crypto_late};
#[cfg(verus_keep_ghost)]
use crate::api::qs_rand;
use crate::glue::{Rand, MAX_FEED};
#[cfg(verus_keep_ghost)]
use crate::glue::{level_kind, level_rank};
use byteq::budget::Budget;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::aead::MAX_UDP_PAYLOAD;
use quic::codes::PROTOCOL_VIOLATION;
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::api_spec::tls_stop::*;
use crate::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_step::lemma_feed_tls;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{lemma_fed_none, lemma_fed_trans, tls_fed_by};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// `tls_step`'s charge: the completion getter, `superseded`, two feeds and the sync.
pub open spec fn x_tls_step(max: nat) -> nat {
    k_h3s() + (k_h3s() + k_bytes(0)) + x_feeds(max) + 4 * k_h3s()
}

/// The feeds of one TLS step: Initial's (the only one that may send a flight), then Handshake's; or 1-RTT's alone, which
/// costs as Handshake's.
pub open spec fn x_feeds(max: nat) -> nat {
    x_feed(Level::Initial, max) + x_feed(Level::Handshake, max)
}

/// Every level holds at most `x` positions more than `v_crypto_held_ok` allows: what a datagram of `x` bytes adds.
pub open spec fn held_ok_plus(c: SpecConn, x: nat) -> bool {
    forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER + x
}

/// D6's induction, closed: each level is back within `MAX_CRYPTO_BUFFER` or drained.
pub proof fn lemma_held_ok_of(c: SpecConn)
    requires
        conn_inv(c),
        v_loads_ok(c),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, k),
    ensures
        v_crypto_held_ok(c),
{
    assert forall|k: PacketKind|
        #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER && c.v_crypto_base_spec(k) <= c.v_crypto_contiguous_spec(k)
            && c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        if v_crypto_drained(c, k) {
            assert(c.v_crypto_held(k) <= c.v_crypto_contiguous_spec(k) - c.v_crypto_base_spec(k) + MAX_CRYPTO_BUFFER);
        }
    }
}

/// Each level within `MAX_CRYPTO_BUFFER` or drained, from the three levels one by one.
pub proof fn lemma_held_levels(c: SpecConn)
    requires
        v_crypto_drained(c, PacketKind::OneRtt),
        c.v_crypto_held(PacketKind::Initial) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, PacketKind::Initial),
        c.v_crypto_held(PacketKind::Handshake) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, PacketKind::Handshake),
    ensures
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, k),
{
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, k) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

/// G7 over the feeds from `v0`: a stop is one feed's refusal, the feed from `v0` at the level TLS reads or the Handshake feed after an
/// Initial feed from `v0` that went on.
#[verifier::opaque]
pub open spec fn feed_stop_ok(v0: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat, was: bool) -> bool {
    v0.h3s.conn.v_phase_spec() is Open && !(v.h3s.conn.v_phase_spec() is Open) ==> exists|m: SpecQuicServer,
        n: SpecQuicServer, l: Level, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(m, n, l, now, r, was, max,
        false, w, wb) && m.h3s.conn.v_phase_spec() is Open && n.h3s == v.h3s && n.tls == v.tls && (m == v0 && l == first_level(v0, was) || l is Handshake
        && exists|wi: SpecQuicServer, bi: Seq<u8>| #[trigger] qs_ensures_feed(v0, m, Level::Initial, now, r, false, max,
        true, wi, bi))
}

/// S4 over the feeds from `v0` (`was`: 1-RTT was complete): the first feed's close, and the Handshake feed's after an
/// Initial feed that went on.
#[verifier::opaque]
pub open spec fn feeds_stopped(v0: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat, was: bool) -> bool {
    v0.h3s.conn.v_phase_spec() is Open ==> {
        &&& stopped(v.h3s.conn, first_feed_stop(v0, was, max, r.tls))
        &&& !was && v0.level is Initial && first_feed_stop(v0, was, max, r.tls) is None ==> exists|m: SpecQuicServer|
            #[trigger] initial_fed(v0, m, now, r, max) && (!(m.level is OneRtt) ==> stopped(
                v.h3s.conn, feed_stop(m, Level::Handshake, max, r.tls)))
    }
}

/// `feeds_stopped` of `feed_hs_levels`.
proof fn lemma_hs_stopped(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        fed_i ==> qs_ensures_feed(v0, v1, Level::Initial, now, r, false, max, ok1, w1.0, w1.1),
        !fed_i ==> v1 == v0 && ok1,
        fed_h ==> ok1 && qs_ensures_feed(v1, v, Level::Handshake, now, r, false, max, o2, w2.0, w2.1),
        !fed_h ==> v == v1,
        fed_i == (v0.level is Initial),
        fed_h == (ok1 && !(v1.level is OneRtt)),
    ensures
        feeds_stopped(v0, v, now, r, max, false),
{
    reveal(feeds_stopped);
    if v0.h3s.conn.v_phase_spec() is Open && fed_i && ok1 {
        assert(qs_ensures_feed(v0, v1, Level::Initial, now, r, false, max, true, w1.0, w1.1));
        assert(initial_fed(v0, v1, now, r, max));
    }
}

/// `feed_stop_ok` of `feed_hs_levels`: the Initial feed (`fed_i`) from `v0` to `v1`, then the Handshake feed (`fed_h`)
/// from `v1` to `v` when the first went on.
pub proof fn lemma_hs_stop(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        fed_i ==> qs_ensures_feed(v0, v1, Level::Initial, now, r, false, max, ok1, w1.0, w1.1),
        !fed_i ==> v1 == v0 && ok1,
        fed_h ==> ok1 && qs_ensures_feed(v1, v, Level::Handshake, now, r, false, max, o2, w2.0, w2.1),
        !fed_h ==> v == v1,
        fed_i ==> v0.level is Initial,
        fed_h && !fed_i ==> v0.level is Handshake,
    ensures
        feed_stop_ok(v0, v, now, r, max, false),
{
    reveal(feed_stop_ok);
    if v0.h3s.conn.v_phase_spec() is Open && !(v.h3s.conn.v_phase_spec() is Open) {
        if fed_i && !(v1.h3s.conn.v_phase_spec() is Open) {
            assert(!ok1);
            assert(qs_ensures_feed(v0, v1, Level::Initial, now, r, false, max, false, w1.0, w1.1));
        } else {
            assert(fed_h && !o2);
            assert(qs_ensures_feed(v1, v, Level::Handshake, now, r, false, max, false, w2.0, w2.1));
        }
    }
}

/// The feeds' outcome from `v0` (`feed_levels`): `was` is whether 1-RTT was complete.
#[verifier::opaque]
pub open spec fn levels_post(v0: SpecQuicServer, v: SpecQuicServer, was: bool, rt: Seq<u8>) -> bool {
    &&& qsg_core_ok(v)
    &&& v == (SpecQuicServer {
        h3s: h3s_moved(v0.h3s, v.h3s),
        tls: v.tls,
        keys: v.keys, kp: v.kp, sec: v.sec,
        level: v.level,
        init_end: v.init_end,
        fed_i: v.fed_i,
        fed_h: v.fed_h,
        init_rx: v.init_rx,
        log: v.log,
        ..v0
    })
    &&& kp_step(v0, v)
    &&& kp_ok(v0) ==> tls_told(v0, v)
    &&& v_fed_kept(v.h3s.conn, v0.h3s.conn)
    &&& v.h3s.conn.now == v0.h3s.conn.now
    &&& ended_ok(v0) ==> ended_ok(v)
    &&& h3s_conn_only(v0.h3s, v.h3s)
    &&& v.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log()
    &&& v.tls.cfg == v0.tls.cfg
    &&& tls_fed_by(v0.tls, v.tls, rt)
    &&& log_by(v0.log, v.log, None, rt)
    &&& v.tls.hs.phase is Failed && !(v0.tls.hs.phase is Failed) && !was ==> v.keys[2] is None
    &&& was ==> v.keys[2] == v0.keys[2]
    &&& v.h3s.conn.v_phase_spec() is Open ==> forall|k: PacketKind|
        #[trigger] v.h3s.conn.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(v.h3s.conn, k)
}

/// One feed's frame, as `feed` ensures it.
spec fn feed_frame(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& n.tls.cfg == o.tls.cfg
    &&& n == (SpecQuicServer {
        h3s: h3s_moved(o.h3s, n.h3s),
        tls: n.tls,
        keys: n.keys, kp: n.kp, sec: n.sec,
        level: n.level,
        init_end: n.init_end,
        fed_i: n.fed_i,
        fed_h: n.fed_h,
        init_rx: n.init_rx,
        log: n.log,
        ..o
    })
}

/// One of `feed_hs_levels`' feeds, at level `l`: as `feed` ensures it when it runs (`go`), else nothing. Opaque: the
/// body only passes it to `lemma_hs_post`.
#[verifier::opaque]
spec fn hs_part(o: SpecQuicServer, n: SpecQuicServer, l: Level, now: u64, r: SpecRand, max: nat, go: bool, ok: bool,
    w: (SpecQuicServer, Seq<u8>)) -> bool {
    if go {
        qs_ensures_feed(o, n, l, now, r, false, max, ok, w.0, w.1) && kp_step(o, n) && feed_frame(o, n) && (ended_ok(o) ==> ended_ok(n))
            && (kp_ok(o) ==> tls_told(o, n))
    } else {
        n == o && ok
    }
}

/// `feed_hs_levels`' held bytes: with both feeds done and the connection still open, every level is back within
/// `MAX_CRYPTO_BUFFER` or drained.
#[verifier::spinoff_prover]
proof fn lemma_hs_held(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        fed_i ==> qs_ensures_feed(v0, v1, Level::Initial, now, r, false, max, ok1, w1.0, w1.1),
        !fed_i ==> v1 == v0 && ok1,
        fed_h ==> ok1 && qs_ensures_feed(v1, v, Level::Handshake, now, r, false, max, o2, w2.0, w2.1),
        !fed_h ==> v == v1,
        fed_i == (v0.level is Initial),
        fed_h == (ok1 && !(v1.level is OneRtt)),
        qsg_core_ok(v1),
        conn_inv(v0.h3s.conn),
        conn_inv(v.h3s.conn),
        !v0.h3s.conn.v_live(PacketKind::OneRtt),
        held_ok_plus(v0.h3s.conn, max),
        !(v0.level is Initial) ==> v_crypto_drained(v0.h3s.conn, PacketKind::Initial),
        v.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|k: PacketKind| #[trigger] v.h3s.conn.v_crypto_held(k) <= MAX_CRYPTO_BUFFER || v_crypto_drained(v.h3s.conn, k),
{
    let c0 = v0.h3s.conn;
    let c = v.h3s.conn;
    reveal(qsg_init_ok);
    lemma_kept_refl(c0);
    assert(v_crypto_drained(c0, PacketKind::OneRtt));
    assert(c0.v_crypto_held(PacketKind::Initial) <= MAX_CRYPTO_BUFFER + max);
    assert(c0.v_crypto_held(PacketKind::Handshake) <= MAX_CRYPTO_BUFFER + max);
    if fed_h {
        lemma_fed_kept_trans(c, v1.h3s.conn, c0);
    }
    assert(v_crypto_drained(c, PacketKind::OneRtt));
    assert(c.v_crypto_held(PacketKind::Initial) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, PacketKind::Initial));
    assert(c.v_crypto_held(PacketKind::Handshake) <= MAX_CRYPTO_BUFFER || v_crypto_drained(c, PacketKind::Handshake));
    lemma_held_levels(c);
}

/// The Initial feed did not complete the handshake.
proof fn lemma_initial_on(v0: SpecQuicServer, v1: SpecQuicServer, now: u64, r: SpecRand, max: nat, go: bool, ok: bool, w: (SpecQuicServer, Seq<u8>))
    requires
        hs_part(v0, v1, Level::Initial, now, r, max, go, ok, w),
        ok,
        qsg_core_ok(v0),
        qsg_core_ok(v1),
        !v0.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        on_level(v1, Level::Handshake),
{
    hide(tls::server::spec_on_crypto);
    reveal(hs_part);
    reveal(qs_ensures_feed);
    reveal(qsg_done_ok);
    let t = v0.tls;
    if go && v1.h3s.conn.v_phase_spec() is Open && w.1.len() > 0 {
        crate::api_spec::qs_fed::lemma_initial_goes_on(t.cfg, t.tp, t.hs, w.1, r.tls);
    }
}

/// `feed_hs_levels`' outcome from its two feeds.
#[verifier::spinoff_prover]
proof fn lemma_hs_post(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        hs_part(v0, v1, Level::Initial, now, r, max, fed_i, ok1, w1),
        hs_part(v1, v, Level::Handshake, now, r, max, fed_h, o2, w2),
        fed_i == (v0.level is Initial),
        fed_h == (ok1 && !(v1.level is OneRtt)),
        qsg_core_ok(v1),
        qsg_core_ok(v),
        conn_inv(v0.h3s.conn),
        conn_inv(v.h3s.conn),
        !v0.h3s.conn.v_live(PacketKind::OneRtt),
        held_ok_plus(v0.h3s.conn, max),
        !(v0.level is Initial) ==> v_crypto_drained(v0.h3s.conn, PacketKind::Initial),
    ensures
        levels_post(v0, v, false, r.tls),
        feed_stop_ok(v0, v, now, r, max, false),
        feeds_stopped(v0, v, now, r, max, false),
        conn_cids_by(v0.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
{
    hide(qs_ensures_feed);
    reveal(hs_part);
    lemma_hs_stop(v0, v1, v, now, r, max, fed_i, ok1, w1, fed_h, o2, w2);
    lemma_hs_stopped(v0, v1, v, now, r, max, fed_i, ok1, w1, fed_h, o2, w2);
    lemma_hs_cids(v0, v1, v, now, r, max, fed_i, ok1, w1, fed_h, o2, w2);
    lemma_hs_levels(v0, v1, v, now, r, max, fed_i, ok1, w1, fed_h, o2, w2);
}

/// The CIDs issued by the two feeds are the call's draws.
proof fn lemma_hs_cids(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        hs_part(v0, v1, Level::Initial, now, r, max, fed_i, ok1, w1),
        hs_part(v1, v, Level::Handshake, now, r, max, fed_h, o2, w2),
    ensures
        conn_cids_by(v0.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
{
    lemma_part_cids(v0, v1, Level::Initial, now, r, max, fed_i, ok1, w1);
    lemma_part_cids(v1, v, Level::Handshake, now, r, max, fed_h, o2, w2);
    lemma_cids_by_trans(v0.h3s.conn, v1.h3s.conn, v.h3s.conn, qs_rand_cids(r));
}

/// One feed's CIDs, or none.
proof fn lemma_part_cids(o: SpecQuicServer, n: SpecQuicServer, l: Level, now: u64, r: SpecRand, max: nat, go: bool, ok: bool,
    w: (SpecQuicServer, Seq<u8>))
    requires
        hs_part(o, n, l, now, r, max, go, ok, w),
    ensures
        conn_cids_by(o.h3s.conn, n.h3s.conn, qs_rand_cids(r)),
{
    reveal(hs_part);
    if !go {
        lemma_kept_refl(o.h3s.conn);
    }
}

/// `lemma_hs_post`'s levels (split for the rlimit).
proof fn lemma_hs_levels(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        hs_part(v0, v1, Level::Initial, now, r, max, fed_i, ok1, w1),
        hs_part(v1, v, Level::Handshake, now, r, max, fed_h, o2, w2),
        fed_i == (v0.level is Initial),
        fed_h == (ok1 && !(v1.level is OneRtt)),
        qsg_core_ok(v1),
        qsg_core_ok(v),
        conn_inv(v0.h3s.conn),
        conn_inv(v.h3s.conn),
        !v0.h3s.conn.v_live(PacketKind::OneRtt),
        held_ok_plus(v0.h3s.conn, max),
        !(v0.level is Initial) ==> v_crypto_drained(v0.h3s.conn, PacketKind::Initial),
    ensures
        levels_post(v0, v, false, r.tls),
{
    hide(qsg_core_ok);
    reveal(hs_part);
    let c0 = v0.h3s.conn;
    let c1 = v1.h3s.conn;
    lemma_kept_refl(c0);
    if fed_h {
        lemma_fed_kept_trans(v.h3s.conn, c1, c0);
        if !fed_i {
            lemma_kp_refl(v0);
        }
        lemma_kp_step_trans(v0, v1, v);
    } else if !fed_i {
        lemma_kp_refl(v0);
    }
    if v.h3s.conn.v_phase_spec() is Open {
        lemma_hs_held(v0, v1, v, now, r, max, fed_i, ok1, w1, fed_h, o2, w2);
    }
    lemma_fed_none(v0.tls, r.tls);
    lemma_by_refl(v0.log, None, r.tls);
    if fed_i {
        lemma_feed_tls(v0, v1, Level::Initial, now, r, false, max, ok1, w1.0, w1.1);
    }
    if fed_h {
        lemma_feed_tls(v1, v, Level::Handshake, now, r, false, max, o2, w2.0, w2.1);
        lemma_fed_trans(v0.tls, v1.tls, v.tls, r.tls);
        lemma_by_trans(v0.log, v1.log, v.log, None, r.tls);
    }
    lemma_hs_told(v0, v1, v, now, r, max, fed_i, ok1, w1, fed_h, o2, w2);
    reveal(levels_post);
}

/// Why TLS closed the connection, over the two feeds.
#[verifier::spinoff_prover]
proof fn lemma_hs_told(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat,
    fed_i: bool, ok1: bool, w1: (SpecQuicServer, Seq<u8>), fed_h: bool, o2: bool, w2: (SpecQuicServer, Seq<u8>))
    requires
        hs_part(v0, v1, Level::Initial, now, r, max, fed_i, ok1, w1),
        hs_part(v1, v, Level::Handshake, now, r, max, fed_h, o2, w2),
        fed_h ==> ok1,
    ensures
        kp_ok(v0) ==> tls_told(v0, v),
{
    hide(kp_ok);
    reveal(hs_part);
    if kp_ok(v0) {
        if !fed_i {
            lemma_tls_told_on(v0, v0);
        }
        if fed_h && fed_i {
            assert(ok1 && v0.h3s.conn.v_phase_spec() is Open ==> v1.h3s.conn.v_phase_spec() is Open) by { reveal(qs_ensures_feed); }
            assert(unfed(v0.log, v.log) ==> unfed(v0.log, v1.log) && unfed(v1.log, v.log)) by {
                reveal(qs_ensures_feed);
                lemma_none_between(v0.log, v1.log, v.log, r.tls);
            }
            lemma_told_trans(v0, v1, v);
        }
    }
}

/// `tls_told` over two parts, the second begun on an open connection if the first was.
proof fn lemma_told_trans(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer)
    requires
        tls_told(v0, v1),
        tls_told(v1, v),
        v0.h3s.conn.v_phase_spec() is Open ==> v1.h3s.conn.v_phase_spec() is Open,
        unfed(v0.log, v.log) ==> unfed(v0.log, v1.log) && unfed(v1.log, v.log),
    ensures
        tls_told(v0, v),
{
    reveal(tls_told);
}

/// Two parts that call TLS in all not once do not each.
proof fn lemma_none_between(a: Seq<crate::glue::TlsCall>, b: Seq<crate::glue::TlsCall>, c: Seq<crate::glue::TlsCall>, rt: Seq<u8>)
    requires
        log_by(a, b, None, rt),
        log_by(b, c, None, rt),
    ensures
        unfed(a, c) ==> unfed(a, b) && unfed(b, c),
{
    reveal(log_by);
    reveal(crate::api_spec::qs_held::log_ext);
    reveal(unfed);
    if unfed(a, c) {
        assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Fed) by {
            assert(c[i] == b[i]);
        }
    }
}

/// The state itself.
proof fn lemma_kp_refl(v: SpecQuicServer)
    ensures
        kp_step(v, v),
{
    lemma_frames_refl(v.h3s.conn);
    lemma_kp_same(v, v);
}

proof fn lemma_kept_frames(c: SpecConn, o: SpecConn)
    requires
        v_fed_kept(c, o),
    ensures
        c.v_frames_same(o),
        c.v_pns_keyed(o),
        c.rx_log == o.rx_log,
        !(o.v_phase_spec() is Open) ==> !(c.v_phase_spec() is Open),
{
}

/// No feed: the outcome is the state itself, closed by `superseded`.
pub proof fn lemma_levels_refl(va: SpecQuicServer, was: bool, rt: Seq<u8>)
    requires
        qsg_core_ok(va),
        !(va.h3s.conn.v_phase_spec() is Open),
    ensures
        levels_post(va, va, was, rt),
{
    reveal(levels_post);
    lemma_fed_none(va.tls, rt);
    lemma_by_refl(va.log, None, rt);
    lemma_kept_refl(va.h3s.conn);
    lemma_kp_refl(va);
    lemma_ext_refl(va.log);
    lemma_frames_refl(va.h3s.conn);
    lemma_tls_told_on(va, va);
}

/// `superseded` let the step go on, or closed: the Initial half of `ended_ok` holds again, and the feeds keep it.
proof fn lemma_ended_again(v0: SpecQuicServer, va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer, was: bool,
    rt: Seq<u8>, cont: bool)
    requires
        qsg_core_ok(v0),
        ended_hs(v0),
        conn_inv(v0.h3s.conn),
        cont ==> va == v0,
        !cont ==> !(va.h3s.conn.v_phase_spec() is Open),
        cont && !(v0.level is Initial) ==> v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v0.init_end,
        levels_post(va, vb, was, rt),
        v.h3s == vb.h3s,
        v.tls == vb.tls,
    ensures
        ended_ok(v),
{
    reveal(levels_post);
    reveal(ended_ok);
    reveal(ended_hs);
    reveal(qsg_init_ok);
    reveal(super::rx::qsg_rx_ok);
}

/// Why the step closed the connection: Initial data past TLS's level, or what a feed's log says.
#[verifier::spinoff_prover]
proof fn lemma_step_told(v0: SpecQuicServer, va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer, was: bool, rt: Seq<u8>, cont: bool)
    requires
        qsg_core_ok(v0),
        cids_kept(v0.h3s.conn, va.h3s.conn),
        tls::api_spec::tls_left_ok(v0.tls),
        cont ==> va == v0,
        !cont ==> vb == va,
        va == (SpecQuicServer { h3s: va.h3s, ..v0 }),
        uncalled(v0, va),
        v_fed_kept(va.h3s.conn, v0.h3s.conn),
        va.h3s.conn.now == v0.h3s.conn.now,
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> !(v0.level is Initial) && allowed_qs_superseded_err(v0) && va.h3s.conn.v_close_spec()
            == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty())),
        levels_post(va, vb, was, rt),
        v.h3s == vb.h3s,
        v.tls == vb.tls,
        v.log == vb.log,
    ensures
        kp_ok(v0) ==> tls_told(v0, v),
{
    if kp_ok(v0) {
        if cont {
            reveal(levels_post);
            lemma_tls_told_same(v0, vb, v);
        } else if v0.h3s.conn.v_phase_spec() is Open {
            assert(past_hellos(v0.tls.hs) && v0.init_end == v0.fed_i) by {
                reveal(qsg_init_ok);
                reveal(qsg_done_ok);
                reveal(qsg_known_ok);
            }
            lemma_superseded_broke(v0);
            lemma_kept_frames(va.h3s.conn, v0.h3s.conn);
            lemma_scid_same(va.h3s.conn, v0.h3s.conn);
            reveal(closed_by_tls);
            reveal(tls_told);
        } else {
            assert(vb.h3s == va.h3s);
            reveal(tls_told);
        }
    }
}

/// S4's two clauses of `qs_ensures_tls_step`, from `feeds_stopped` (split from `lemma_tls_step_post` for the rlimit).
proof fn lemma_tls_step_stops(v0: SpecQuicServer, va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer, now: u64,
    r: SpecRand, max: nat, was: bool, cont: bool)
    requires
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> rfc_crypto_late(initial_trace(v0)),
        !cont ==> vb == va,
        cont ==> va == v0,
        cont && v0.h3s.conn.v_phase_spec() is Open ==> !(!(v0.level is Initial) && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end),
        !cont ==> !(v0.level is Initial) && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end,
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> va.h3s.conn.v_phase_spec() is Closing
            && va.h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty())),
        feeds_stopped(va, vb, now, r, max, was),
        v.h3s == vb.h3s,
    ensures
        v0.h3s.conn.v_phase_spec() is Open ==> stopped(v.h3s.conn, tls_stop(v0, max, r.tls)),
        v0.h3s.conn.v_phase_spec() is Open && !was && v0.level is Initial && tls_stop(v0, max, r.tls) is None
            ==> exists|m: SpecQuicServer| #[trigger] initial_fed(v0, m, now, r, max) && (!(m.level is OneRtt)
            ==> stopped(v.h3s.conn, feed_stop(m, Level::Handshake, max, r.tls))),
{
    reveal(feeds_stopped);
}

/// `qs_ensures_tls_step` from its parts: `superseded` (`v0` to `va`), the feeds (`va` to `vb`, or none), the sync.
#[verifier::spinoff_prover]
pub proof fn lemma_tls_step_post(v0: SpecQuicServer, va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer,
    now: u64, r: SpecRand, max: nat, was: bool, cont: bool)
    requires
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        v_loads_ok(v0.h3s.conn),
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> rfc_crypto_late(initial_trace(v0)),
        va == (SpecQuicServer { h3s: h3s_moved(v0.h3s, va.h3s), ..v0 }),
        v_fed_kept(va.h3s.conn, v0.h3s.conn),
        va.h3s.conn.now == v0.h3s.conn.now,
        h3s_conn_only(v0.h3s, va.h3s),
        va.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log(),
        !(v0.level is Initial) && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end
            ==> !(va.h3s.conn.v_phase_spec() is Open) && vb == va,
        levels_post(va, vb, was, r.tls),
        cont ==> va == v0,
        !cont ==> !(v0.level is Initial) && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end,
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> va.h3s.conn.v_phase_spec() is Closing
            && va.h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty())),
        feed_stop_ok(va, vb, now, r, max, was),
        feeds_stopped(va, vb, now, r, max, was),
        cids_kept(v0.h3s.conn, va.h3s.conn),
        conn_cids_by(va.h3s.conn, vb.h3s.conn, qs_rand_cids(r)),
        conn_inv(vb.h3s.conn),
        v.h3s == vb.h3s,
        v == (SpecQuicServer { keys: v.keys, kp: v.kp, sec: v.sec, ..vb }),
        vb.h3s.conn.v_live(PacketKind::OneRtt) || vb.h3s.conn.v_phase_spec() is Open ==> v.keys[2] == vb.keys[2],
        forall|i: int| 0 <= i < 3 ==> #[trigger] v.keys[i] == vb.keys[i] || v.keys[i] is None,
        kp_step(vb, v),
    ensures
        kp_step(v0, v),
        qs_ensures_tls_step(v0, v, now, r, max),
        qsg_core_ok(v),
        v.tls.cfg == v0.tls.cfg,
        v == (SpecQuicServer {
            h3s: h3s_moved(v0.h3s, v.h3s),
            tls: v.tls,
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            fed_i: v.fed_i,
            fed_h: v.fed_h,
            init_rx: v.init_rx,
            log: v.log,
            ..v0
        }),
{
    reveal(levels_post);
    reveal(feed_stop_ok);
    lemma_kept_frames(va.h3s.conn, v0.h3s.conn);
    lemma_tls_step_stops(v0, va, vb, v, now, r, max, was, cont);
    lemma_kp_same(v0, va);
    lemma_kp_step_trans(v0, va, vb);
    lemma_kp_step_trans(v0, vb, v);
    let c = v.h3s.conn;
    lemma_fed_kept_trans(c, va.h3s.conn, v0.h3s.conn);
    lemma_cids_by_trans(v0.h3s.conn, va.h3s.conn, vb.h3s.conn, qs_rand_cids(r));
    assert(v_loads_ok(c)) by {
        assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
            assert(v0.h3s.conn.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
        }
    }
    if c.v_phase_spec() is Open {
        lemma_held_ok_of(c);
    }
    if v.tls.hs.phase is Failed && !(v0.tls.hs.phase is Failed) && !was {
        assert(v.keys[2] == vb.keys[2] || v.keys[2] is None);
    }
}

/// `allowed_qs_superseded_err`'s reads are the RFC's quantities: `init_end` is past every Initial offset received when TLS
/// left Initial (`qsg_init_ok`), so an offset at or past it is late.
pub proof fn lemma_superseded_rfc(s: SpecQuicServer)
    requires
        qsg_core_ok(s),
        allowed_qs_superseded_err(s),
    ensures
        rfc_crypto_late(initial_trace(s)),
{
    reveal(qsg_init_ok);
    let t = initial_trace(s);
    let p = choose|p: nat| p >= s.init_end as nat && #[trigger] s.v_conn_spec().v_crypto_received(PacketKind::Initial, p);
    let before = t.before->0;
    assert((t.now)(p));
    assert forall|q: nat| #[trigger] before(q) implies q < p by {
        assert(s.init_rx.v_crypto_received(PacketKind::Initial, q));
    }
}

/// What `superseded` leaves of the state it found, for the lemmas that end `tls_step`: closed, since `tls_step` only hands it on.
#[verifier::opaque]
pub(super) open spec fn judged_late(v0: SpecQuicServer, va: SpecQuicServer, was: bool, cont: bool) -> bool {
    &&& was == v0.h3s.conn.v_live(PacketKind::OneRtt)
    &&& v_loads_ok(v0.h3s.conn)
    &&& qsg_core_ok(v0)
    &&& conn_inv(v0.h3s.conn)
    &&& tls::api_spec::tls_left_ok(v0.tls)
    &&& va == (SpecQuicServer { h3s: h3s_moved(v0.h3s, va.h3s), ..v0 })
    &&& uncalled(v0, va)
    &&& v_fed_kept(va.h3s.conn, v0.h3s.conn)
    &&& va.h3s.conn.now == v0.h3s.conn.now
    &&& h3s_conn_only(v0.h3s, va.h3s)
    &&& va.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log()
    &&& cids_kept(v0.h3s.conn, va.h3s.conn)
    &&& cont ==> va == v0
    &&& cont && !(v0.level is Initial) ==> v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v0.init_end
    &&& !cont ==> !(va.h3s.conn.v_phase_spec() is Open) && !(v0.level is Initial)
        && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end
    &&& !cont && v0.h3s.conn.v_phase_spec() is Open ==> {
        &&& allowed_qs_superseded_err(v0)
        &&& rfc_crypto_late(initial_trace(v0))
        &&& va.h3s.conn.v_phase_spec() is Closing
        &&& va.h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
    }
}

/// What `feed_after` and `sync_keys` then did (`tls_step`'s other half).
#[verifier::opaque]
pub(super) open spec fn fed_synced(va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer, now: u64, r: SpecRand, max: nat, was: bool, cont: bool) -> bool {
    &&& !cont ==> vb == va
    &&& levels_post(va, vb, was, r.tls)
    &&& feed_stop_ok(va, vb, now, r, max, was)
    &&& feeds_stopped(va, vb, now, r, max, was)
    &&& conn_cids_by(va.h3s.conn, vb.h3s.conn, qs_rand_cids(r))
    &&& conn_inv(vb.h3s.conn)
    &&& v == (SpecQuicServer { keys: v.keys, kp: v.kp, sec: v.sec, ..vb })
    &&& vb.h3s.conn.v_live(PacketKind::OneRtt) || vb.h3s.conn.v_phase_spec() is Open ==> v.keys[2] == vb.keys[2]
    &&& forall|i: int| 0 <= i < 3 ==> #[trigger] v.keys[i] == vb.keys[i] || v.keys[i] is None
    &&& kp_step(vb, v)
}

/// `tls_step`'s postcondition, of its two halves.
#[verifier::spinoff_prover]
proof fn lemma_tls_step_whole(v0: SpecQuicServer, va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer,
    now: u64, r: SpecRand, max: nat, was: bool, cont: bool)
    requires
        judged_late(v0, va, was, cont),
        fed_synced(va, vb, v, now, r, max, was, cont),
    ensures
        kp_step(v0, v),
        qs_ensures_tls_step(v0, v, now, r, max),
        qsg_core_ok(v),
        v.tls.cfg == v0.tls.cfg,
        v == (SpecQuicServer {
            h3s: h3s_moved(v0.h3s, v.h3s),
            tls: v.tls,
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            fed_i: v.fed_i,
            fed_h: v.fed_h,
            init_rx: v.init_rx,
            log: v.log,
            ..v0
        }),
        ended_hs(v0) ==> ended_ok(v),
        kp_ok(v0) ==> tls_told(v0, v),
{
    reveal(judged_late);
    reveal(fed_synced);
    lemma_tls_step_end(v0, va, vb, v, now, r, max, was, cont);
    lemma_step_told(v0, va, vb, v, was, r.tls, cont);
}

/// `tls_step`'s end: its postcondition, and the Initial half of `ended_ok` kept (one call of it, for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_tls_step_end(v0: SpecQuicServer, va: SpecQuicServer, vb: SpecQuicServer, v: SpecQuicServer,
    now: u64, r: SpecRand, max: nat, was: bool, cont: bool)
    requires
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        v_loads_ok(v0.h3s.conn),
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> rfc_crypto_late(initial_trace(v0)),
        va == (SpecQuicServer { h3s: h3s_moved(v0.h3s, va.h3s), ..v0 }),
        v_fed_kept(va.h3s.conn, v0.h3s.conn),
        va.h3s.conn.now == v0.h3s.conn.now,
        h3s_conn_only(v0.h3s, va.h3s),
        va.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log(),
        !(v0.level is Initial) && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end
            ==> !(va.h3s.conn.v_phase_spec() is Open) && vb == va,
        levels_post(va, vb, was, r.tls),
        cont ==> va == v0,
        !cont ==> !(v0.level is Initial) && v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) > v0.init_end,
        !cont && v0.h3s.conn.v_phase_spec() is Open ==> va.h3s.conn.v_phase_spec() is Closing
            && va.h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty())),
        feed_stop_ok(va, vb, now, r, max, was),
        feeds_stopped(va, vb, now, r, max, was),
        cids_kept(v0.h3s.conn, va.h3s.conn),
        conn_cids_by(va.h3s.conn, vb.h3s.conn, qs_rand_cids(r)),
        conn_inv(vb.h3s.conn),
        v.h3s == vb.h3s,
        v == (SpecQuicServer { keys: v.keys, kp: v.kp, sec: v.sec, ..vb }),
        vb.h3s.conn.v_live(PacketKind::OneRtt) || vb.h3s.conn.v_phase_spec() is Open ==> v.keys[2] == vb.keys[2],
        forall|i: int| 0 <= i < 3 ==> #[trigger] v.keys[i] == vb.keys[i] || v.keys[i] is None,
        kp_step(vb, v),
        qsg_core_ok(v0),
        conn_inv(v0.h3s.conn),
        cont && !(v0.level is Initial) ==> v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v0.init_end,
    ensures
        kp_step(v0, v),
        qs_ensures_tls_step(v0, v, now, r, max),
        qsg_core_ok(v),
        v.tls.cfg == v0.tls.cfg,
        v == (SpecQuicServer {
            h3s: h3s_moved(v0.h3s, v.h3s),
            tls: v.tls,
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            fed_i: v.fed_i,
            fed_h: v.fed_h,
            init_rx: v.init_rx,
            log: v.log,
            ..v0
        }),
        ended_hs(v0) ==> ended_ok(v),
{
    lemma_tls_step_post(v0, va, vb, v, now, r, max, was, cont);
    if ended_hs(v0) {
        lemma_ended_again(v0, va, vb, v, was, r.tls, cont);
    }
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# *  If the packet is from a previously installed encryption level, it
    //# MUST NOT contain data that extends past the end of previously
    //# received data in that flow.
    // scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: run after a datagram whose CRYPTO frames were received.
    /// §4.1.3 on Initial once TLS has left it: data past what it had then closes with PROTOCOL_VIOLATION.
    #[verifier::spinoff_prover]
    pub(super) fn superseded(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (cont: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            old(b).n() >= k_h3s() + k_bytes(0),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer { h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s), ..old(self).view() }),
            qsg_core_ok(final(self).view()),
            uncalled(old(self).view(), final(self).view()),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            cont ==> final(self).s == old(self).s,
            cont && !(old(self).view().level is Initial) ==> v_crypto_drained(final(self).view().h3s.conn, PacketKind::Initial),
            !cont ==> !(final(self).view().h3s.conn.v_phase_spec() is Open),
            !cont ==> !(old(self).view().level is Initial) && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                > old(self).view().init_end,
            // Acceptance (rule 5) and its converse (rule 6).
            !cont && old(self).view().h3s.conn.v_phase_spec() is Open ==> {
                &&& allowed_qs_superseded_err(old(self).view())
                &&& rfc_crypto_late(initial_trace(old(self).view()))
                &&& final(self).view().h3s.conn.v_phase_spec() is Closing
                &&& final(self).view().h3s.conn.v_close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
            },
            !(old(self).view().level is Initial) && old(self).view().h3s.conn.v_crypto_end_spec(PacketKind::Initial)
                > old(self).view().init_end ==> !cont,
            old(b).n() - final(b).n() <= k_h3s() + k_bytes(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_kept_refl(c0);
        }
        if matches!(self.level, Level::Initial) {
            return true;
        }
        let e = self.s.crypto_end(PacketKind::Initial, Tracked(b));
        if e > self.init_end {
            proof {
                assert(c0.v_crypto_received(PacketKind::Initial, (e - 1) as nat));
                lemma_superseded_rfc(v0);
                reveal(qsg_known_ok);
                reveal(qsg_done_ok);
            }
            self.shut(PROTOCOL_VIOLATION, now, Tracked(b));
            proof {
                lemma_upto_kept(v0, self.view(), crate::api_spec::qs_tls::answers(v0.log).len() as int);
            }
            return false;
        }
        proof {
            reveal(qsg_init_ok);
            if v_past_received(c0, PacketKind::Initial, v0.init_end as nat) {
                let p = choose|p: nat| p >= v0.init_end && #[trigger] c0.v_crypto_received(PacketKind::Initial, p);
                assert(p < e);
            }
        }
        true
    }

    /// `feed_levels` once complete: the 1-RTT bytes.
    #[verifier::spinoff_prover]
    fn feed_one_rtt(&mut self, now: u64, r: &Rand, max: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            max <= MAX_FEED,
            old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            held_ok_plus(old(self).view().h3s.conn, max as nat),
            old(b).n() >= x_feeds(max as nat),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            levels_post(old(self).view(), final(self).view(), true, r.tls@),
            feed_stop_ok(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat, true),
            feeds_stopped(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat, true),
            old(b).n() - final(b).n() <= x_feeds(max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_feed(),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        let (ok, Ghost(wx)) = self.feed(Level::OneRtt, now, r, true, max, Tracked(b));
        proof {
            reveal(feed_stop_ok);
            reveal(feeds_stopped);
            let v = self.view();
            if v0.h3s.conn.v_phase_spec() is Open && !(v.h3s.conn.v_phase_spec() is Open) {
                assert(qs_ensures_feed(v0, v, Level::OneRtt, now, qs_rand(*r), true, max as nat, ok, wx.0, wx.1));
                assert(!ok) by { reveal(qs_ensures_feed); }
            }
            lemma_feed_tls(v0, v, Level::OneRtt, now, qs_rand(*r), true, max as nat, ok, wx.0, wx.1);
            reveal(qs_ensures_feed);
            let c = self.view().h3s.conn;
            self.s.lemma_wf();
            assert(c0.v_crypto_held(PacketKind::OneRtt) <= MAX_CRYPTO_BUFFER + max);
            assert(c.v_live(PacketKind::OneRtt));
            reveal(levels_post);
        }
    }

    /// One of `feed_hs_levels`' feeds, or nothing (`go` false).
    #[verifier::spinoff_prover]
    fn feed_hs_part(&mut self, go: bool, l: Level, now: u64, r: &Rand, max: usize, Tracked(b): Tracked<&mut Budget>)
        -> (res: (bool, Ghost<(SpecQuicServer, Seq<u8>)>))
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            go ==> level_rank(l) >= level_rank(old(self).view().level),
            go ==> on_level(old(self).view(), l),
            !(l is OneRtt),
            // TLS is at Initial only before the handshake completes.
            go && l is Initial ==> !old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            max <= MAX_FEED,
            old(b).n() >= x_feed(l, max as nat),
        ensures
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            qsg_core_ok(final(self).view()),
            hs_part(old(self).view(), final(self).view(), l, now, qs_rand(*r), max as nat, go, res.0, res.1@),
            old(b).n() - final(b).n() <= x_feed(l, max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_feed(),
    {
        hide(qs_ensures_feed);
        proof { reveal(hs_part); }
        if go {
            self.feed(l, now, r, false, max, Tracked(b))
        } else {
            (true, Ghost((self.view(), Seq::<u8>::empty())))
        }
    }

    /// `feed_levels` before completion: Initial while TLS is there, then Handshake unless TLS completed.
    #[verifier::spinoff_prover]
    fn feed_hs_levels(&mut self, now: u64, r: &Rand, max: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            max <= MAX_FEED,
            !old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            held_ok_plus(old(self).view().h3s.conn, max as nat),
            !(old(self).view().level is Initial) ==> v_crypto_drained(old(self).view().h3s.conn, PacketKind::Initial),
            old(b).n() >= x_feeds(max as nat),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            levels_post(old(self).view(), final(self).view(), false, r.tls@),
            feed_stop_ok(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat, false),
            feeds_stopped(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat, false),
            old(b).n() - final(b).n() <= x_feeds(max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + 2 * m_feed(),
    {
        hide(qsg_core_ok);
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
        }
        let gi = matches!(self.level, Level::Initial);
        let (ok1, Ghost(w1)) = self.feed_hs_part(gi, Level::Initial, now, r, max, Tracked(b));
        let ghost v1 = self.view();
        let gh = ok1 && !matches!(self.level, Level::OneRtt);
        proof {
            if gh {
                self.s.lemma_wf();
                lemma_initial_on(v0, v1, now, qs_rand(*r), max as nat, gi, ok1, w1);
            }
        }
        assert(self.view().h3s.conn.now == v0.h3s.conn.now) by {
            reveal(hs_part);
            reveal(qs_ensures_feed);
        }
        let (o2, Ghost(w2)) = self.feed_hs_part(gh, Level::Handshake, now, r, max, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_hs_post(v0, v1, self.view(), now, qs_rand(*r), max as nat, gi, ok1, w1, gh, o2, w2);
        }
    }

    /// The feeds when `superseded` let them run (`cont`), else nothing.
    #[verifier::spinoff_prover]
    fn feed_after(&mut self, cont: bool, was: bool, now: u64, r: &Rand, max: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            max <= MAX_FEED,
            cont ==> was == old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            cont ==> held_ok_plus(old(self).view().h3s.conn, max as nat),
            cont && !(old(self).view().level is Initial) ==> v_crypto_drained(
                old(self).view().h3s.conn,
                PacketKind::Initial,
            ),
            !cont ==> !(old(self).view().h3s.conn.v_phase_spec() is Open),
            old(b).n() >= x_feeds(max as nat),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            levels_post(old(self).view(), final(self).view(), was, r.tls@),
            feed_stop_ok(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat, was),
            feeds_stopped(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat, was),
            !cont ==> final(self).view() == old(self).view(),
            old(b).n() - final(b).n() <= x_feeds(max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + 2 * m_feed(),
    {
        if cont {
            if was {
                self.feed_one_rtt(now, r, max, Tracked(b));
            } else {
                self.feed_hs_levels(now, r, max, Tracked(b));
            }
        } else {
            proof {
                lemma_levels_refl(self.view(), was, r.tls@);
                reveal(feed_stop_ok);
                reveal(feeds_stopped);
            }
        }
    }

    /// TLS's step on the CRYPTO bytes a datagram added: §4.1.3's check, the feeds, then the key sync.
    #[verifier::spinoff_prover]
    pub(super) fn tls_step(&mut self, now: u64, r: &Rand, max: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            old(self).view().keys.len() == 3,
            max <= MAX_FEED,
            held_ok_plus(old(self).view().h3s.conn, max as nat),
            v_loads_ok(old(self).view().h3s.conn),
            old(b).n() >= x_tls_step(max as nat),
        ensures
            final(self).view().tls.cfg == old(self).view().tls.cfg,
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            qsg_core_ok(final(self).view()),
            qsg_keys_ok(final(self).view()),
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                tls: final(self).view().tls,
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                init_rx: final(self).view().init_rx,
                log: final(self).view().log,
                ..old(self).view()
            }),
            qs_ensures_tls_step(old(self).view(), final(self).view(), now, qs_rand(*r), max as nat),
            ended_hs(old(self).view()) ==> ended_ok(final(self).view()),
            kp_step(old(self).view(), final(self).view()),
            kp_ok(old(self).view()) ==> tls_told(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_tls_step(max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + 2 * m_feed() + m_h3s_close(0),
    {
        hide(qs_ensures_tls_step);
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            self.tls.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let was = self.s.is_live(PacketKind::OneRtt, Tracked(b));
        let cont = self.superseded(now, Tracked(b));
        let ghost va = self.view();
        proof {
            if cont {
                assert(va == v0);
            }
            assert(judged_late(v0, va, was, cont)) by {
                reveal(judged_late);
            }
        }
        self.feed_after(cont, was, now, r, max, Tracked(b));
        let ghost vb = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        self.sync_keys(Tracked(b));
        proof {
            assert(fed_synced(va, vb, self.view(), now, qs_rand(*r), max as nat, was, cont)) by {
                reveal(fed_synced);
            }
            lemma_tls_step_whole(v0, va, vb, self.view(), now, qs_rand(*r), max as nat, was, cont);
        }
    }
}

} // verus!

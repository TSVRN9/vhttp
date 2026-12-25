//! What AEAD_LIMIT_REACHED is for (RFC 9001 §6.6), over the server's calls: how many packets a call adds to those that failed
//! authentication, and to those sealed under the key in use. A connection closes with that code only if the one before the call was within the
//! call's own packets of a limit (`near_limit`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::qsg::rans::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::{is_tls, no_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::log_ext;
#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ran::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::tp::TransportParams;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::{installed, installs, one_rtt_from};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_taken::{rx_ext, rx_logged};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::largest3;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[allow(unused_imports)]
use quic::protect::*;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use quic::api_spec::opened::packet_after;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::opens_1rtt;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[allow(unused_imports)]
use quic::aead::MAX_UDP_PAYLOAD;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_sealed::has_one_rtt;

verus! {

/// The packets of the datagram `d` from `off` on.
pub open spec fn pkts_from(d: Seq<u8>, off: nat) -> nat
    decreases d.len() - off,
{
    if off >= d.len() {
        0
    } else if packet_after(d, off) <= off {
        1
    } else {
        1 + pkts_from(d, packet_after(d, off))
    }
}

/// The packets that `v` counts as failed.
pub open spec fn fails(v: SpecQuicServer) -> nat {
    rx_failed(v.kp, v.failed_lh)
}

/// The packets of the datagram kept until the handshake completes.
pub open spec fn held_pkts(v: SpecQuicServer) -> nat {
    match v.stash {
        Some(s) => pkts_from(s.0, 0),
        None => 0,
    }
}

/// `b` counts no packet sealed that `a` did not.
pub open spec fn seals_none(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>) -> bool {
    b matches Some(y) ==> match a {
        Some(x) => y.gen == x.gen && y.sent == x.sent || y.sent == 0,
        None => y.sent == 0,
    }
}

/// From `a` to `b` at most `n` packets more failed, and none was sealed.
#[verifier::opaque]
pub open spec fn spent(a: SpecQuicServer, b: SpecQuicServer, n: nat) -> bool {
    fails(b) <= fails(a) + n && seals_none(a.kp, b.kp)
}

/// AEAD_LIMIT_REACHED can be due on `v`, with `n` packets more, those of the datagram kept among them.
pub open spec fn near_limit(v: SpecQuicServer, n: nat) -> bool {
    ||| fails(v) + held_pkts(v) + n > integ_limit()
    ||| v.kp matches Some(k) && k.sent >= ku_close_at()
}

proof fn lemma_spent_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, n: nat, m: nat)
    requires
        spent(a, b, n),
        spent(b, c, m),
    ensures
        spent(a, c, n + m),
{
    reveal(spent);
}

proof fn lemma_spent_due(a: SpecQuicServer, b: SpecQuicServer, n: nat, now: u64)
    requires
        spent(a, b, n),
        qs_close_due(b, now),
    ensures
        near_limit(a, n),
{
    reveal(spent);
}

proof fn lemma_spent_glue(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        spent(a, b, 0),
{
    reveal(spent);
}

proof fn lemma_spent_close(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        spent(a, b, 0),
{
    reveal(spent);
}

/// One packet.
#[verifier::spinoff_prover]
proof fn lemma_one_fails(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        off < d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& rx_failed(u.1, u.2) <= rx_failed(kp, f) + 1
            &&& seals_none(kp, u.1)
            &&& u.1 is Some ==> kp is Some
            &&& u.0 matches Ok((_, n)) ==> n > 0 ==> off + n == packet_after(d, off)
        }),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(kp_refused);
    lemma_header_bounds(d.skip(off as int));
}

/// The walk from `off` on: at most the packets it walked over failed.
#[verifier::spinoff_prover]
proof fn lemma_walk_fails(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            &&& rx_failed(r.2, r.3) <= rx_failed(kp, f) + pkts_from(d, off)
            &&& seals_none(kp, r.2)
            &&& r.2 is Some ==> kp is Some
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(packet_after);
    if off < d.len() && !rx_over(kp, f) {
        lemma_one_fails(d, off, keys, kp, f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        if let Ok((p, n)) = u.0 {
            if n > 0 && off + n <= d.len() {
                lemma_walk_fails(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            }
        }
    }
}

proof fn lemma_dgram_fails(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    ensures
        ({
            let o = rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto);
            rx_failed(o.1, o.2) <= rx_failed(kp, f) + pkts_from(d, 0) && seals_none(kp, o.1)
        }),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_walk_fails(d, 0, keys, kp, f, largest, nn, now, pto);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_spent_refed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        spent(a, b, pkts_from(d, 0)),
{
    reveal(h3s_step_refeed_kp);
    reveal(spent);
    let c = a.h3s.conn;
    lemma_dgram_fails(d, rx_keys(seq![None, None, a.keys[2]], opens_1rtt(c)), a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
}

#[verifier::spinoff_prover]
proof fn lemma_spent_received(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        spent(a, b, pkts_from(d, 0)),
{
    reveal(h3s_step_receive_kp);
    reveal(spent);
    let c = a.h3s.conn;
    lemma_dgram_fails(d, rx_keys(a.keys, opens_1rtt(c)), a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
}

/// What each part of a receive spends, if it fed `d` again (`refed`) or not.
pub open spec fn parts_spent(old: SpecQuicServer, d: Seq<u8>, new: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, refed: bool) -> bool {
    let n = pkts_from(d, 0);
    &&& spent(old, s1, n) && spent(s1, s2, 0) && spent(s3, s3c, 0) && spent(s3c, new, 0)
    &&& if refed { spent(s2, s2b, n) && spent(s2b, s3, 0) && new.stash is None } else { s3 == s2 }
    &&& new.stash is None || new.stash == old.stash || (new.stash matches Some(x) && x.0 == d)
}

#[verifier::spinoff_prover]
proof fn lemma_receive_parts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        parts_spent(old, d, new, s1, s2, s2b, s3, s3c, refed),
{
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    lemma_spent_received(old, s1, d, path, now, r.conn);
    lemma_spent_glue(s1, s2);
    if refed {
        lemma_spent_refed(s2, s2b, d, path, now, r.refeed);
        lemma_spent_glue(s2b, s3);
        lemma_live_after(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
    lemma_spent_close(s3, s3c, now);
    lemma_spent_glue(s3c, new);
    refed
}

/// `receive`, up to the limits' check and after it: each packet of `d` is opened at most twice.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_mid_spent(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        qs_close_due(s3, now) ==> near_limit(old, 2 * pkts_from(d, 0)),
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old) + 2 * pkts_from(d, 0),
        seals_none(old.kp, new.kp),
{
    hide(receive_mid_kp);
    let refed = lemma_receive_parts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_parts_sum(old, d, now, new, s1, s2, s2b, s3, s3c, refed);
}

#[verifier::spinoff_prover]
proof fn lemma_parts_sum(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, refed: bool)
    requires
        parts_spent(old, d, new, s1, s2, s2b, s3, s3c, refed),
    ensures
        qs_close_due(s3, now) ==> near_limit(old, 2 * pkts_from(d, 0)),
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old) + 2 * pkts_from(d, 0),
        seals_none(old.kp, new.kp),
{
    hide(pkts_from);
    let n = pkts_from(d, 0);
    let m = if refed { 2 * n } else { n };
    lemma_spent_trans(old, s1, s2, n, 0);
    if refed {
        lemma_spent_trans(old, s2, s2b, n, n);
        lemma_spent_trans(old, s2b, s3, 2 * n, 0);
    }
    if qs_close_due(s3, now) {
        lemma_spent_due(old, s3, m, now);
    }
    lemma_spent_trans(old, s3, s3c, m, 0);
    lemma_spent_trans(old, s3c, new, m, 0);
    reveal(spent);
}

/// A receive that completed the handshake keeps no datagram.
#[verifier::spinoff_prover]
proof fn lemma_live_after(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt),
    ensures
        new.stash is None,
{
    assert(!hs_waits(s3c));
}

/// The limits' check of a pump that refed the stash.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_mid_spent(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
        new.stash == old.stash || new.stash is None,
    ensures
        pump_refeeds(old, s2) && qs_close_due(s3, now) ==> near_limit(old, 0),
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old),
        seals_none(old.kp, new.kp),
{
    lemma_spent_glue(old, s2);
    if pump_refeeds(old, s2) {
        let (d, p) = old.stash->Some_0;
        let n = pkts_from(d, 0);
        lemma_spent_refed(s2, s2b, d, p, now, r.refeed);
        lemma_spent_glue(s2b, s3);
        lemma_spent_close(s3, s3c, now);
        lemma_spent_glue(s3c, new);
        lemma_spent_trans(old, s2, s2b, 0, n);
        lemma_spent_trans(old, s2b, s3, n, 0);
        reveal(spent);
        lemma_spent_trans(old, s3, s3c, n, 0);
        lemma_spent_trans(old, s3c, new, n, 0);
        reveal(spent);
    } else {
        reveal(spent);
        assert(spent(s2, s3c, 0));
        lemma_spent_trans(old, s2, s3c, 0, 0);
        lemma_spent_glue(s3c, new);
        lemma_spent_trans(old, s3c, new, 0, 0);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_receive_spent(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old) + 2 * pkts_from(d, 0),
        seals_none(old.kp, new.kp),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_mid_spent(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

#[verifier::spinoff_prover]
pub proof fn lemma_pump_spent(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old),
        seals_none(old.kp, new.kp),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_pump_mid_spent(old, now, r, new, s2, s2b, s3, s3c);
}

proof fn lemma_accept_fails(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>)
    ensures
        accept_failed(d, k) <= pkts_from(d, 0),
{
    reveal(accept_failed);
    lemma_dgram_fails(d, rx_keys(k, false), None, 0, seq![None, None, None], k[0]->Some_0, 0, 0);
}

/// A connection just accepted.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_spent(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        fails(q) + held_pkts(q) <= pkts_from(d, 0),
        seals_none(None, q.kp),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    lemma_accept_fails(d, k);
    lemma_spent_glue(s1, s2);
    lemma_spent_glue(s2, q);
    reveal(spent);
}

/// `transmit`'s key phase: from `v`, the one its packets are sealed in, to `b`: at most one more, if a 1-RTT packet is among `ps`.
pub open spec fn seals_one(v: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, ps: Option<Seq<SpecOutPacket>>) -> bool {
    b matches Some(y) ==> (v matches Some(x) && y.gen == x.gen && y.sent <= x.sent + if ps is Some && has_one_rtt(ps->Some_0) { 1nat } else { 0 })
}

/// `transmit`: nothing more failed; the limits were near before it if it found one due; and it counts what it sealed.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_spent(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old),
        seals_none(old.kp, qs_updated(old, now, p is Some).kp),
        seals_one(qs_updated(old, now, p is Some).kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        }),
{
    reveal(transmit_step);
    let v = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(v, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    assert(m.kp == v.kp && m.log == v.log);
    if p is Some {
        let l = new.v_conn_spec().v_out_log().last();
        crate::qsg::kp::lemma_protect_keeps(l, m.keys, m.kp);
        crate::updates::lemma_transmit_shape(old, now, new, p->Some_0, out);
        if m.kp is Some {
            lemma_sent_one(l.packets, m.keys, m.kp->Some_0);
        }
    }
}

/// Only its last packet is a 1-RTT one.
#[verifier::spinoff_prover]
proof fn lemma_sent_one(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    requires
        ps.len() > 0,
        quic::conn::one_rtt_last(ps),
    ensures
        ({
            let z = protect_keyed_kp(ps, keys, k).1;
            z.gen == k.gen && z.failed == k.failed && z.sent <= k.sent + if has_one_rtt(ps) { 1nat } else { 0 }
        }),
{
    hide(rfc_protect_kp);
    hide(rfc_protect);
    let q = ps.drop_last();
    assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]).kind is OneRtt) by {
        assert(q[i] == ps[i]);
    }
    crate::updates::lemma_sealed_sum(q, keys, k);
    assert(ps.last() == ps[ps.len() - 1]);
}

/// The limits' check of a transmit, on `i`.
pub proof fn lemma_transmit_due(old: SpecQuicServer, now: u64, sends: bool)
    ensures
        qs_close_due(qs_updated(old, now, sends), now) ==> near_limit(old, 0),
{
}

/// The calls that take no datagram, and do not send or pump.
#[verifier::spinoff_prover]
pub proof fn lemma_other_spent(old: SpecQuicServer, new: SpecQuicServer)
    requires
        ({
            ||| exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev)
            ||| exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)
            ||| crate::why_known::app_call(old, new)
        }),
    ensures
        fails(new) + held_pkts(new) <= fails(old) + held_pkts(old),
        seals_none(old.kp, new.kp),
{
    if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        reveal(timeout_step);
    } else {
        assert(qs_h3s_only(old, new)) by {
            reveal(qs_reset_step);
            reveal(respond_step);
            reveal(send_body_step);
        }
    }
}

} // verus!

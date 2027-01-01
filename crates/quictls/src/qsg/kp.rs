//! The glue's 1-RTT key phase (RFC 9001 §6): what each step keeps of it (`kp_ok`, `kp_step`), the key-phase walk of one
//! datagram (`kp_moved`), and the exec helpers (the keys of the phase after next, the secrets after a rotation,
//! AEAD_LIMIT_REACHED).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cost::*;
use super::inv::*;
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_gen::*;
#[allow(unused_imports)]
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_keyed::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use byteq::wipe::*;
use crate::keys::{next_keys, next_secret};
#[cfg(verus_keep_ghost)]
use crate::keys::{x_next_secret, x_packet_keys};
use byteq::budget::{tick, Budget};
use quic::aead::{KeyPair, PacketKeys, SpecKeyPair};
use quic::api::p4d::{H3sKpApi, KeyPhaseApi};
#[cfg(verus_keep_ghost)]
use quic::api::p4d::{opt_kp_view, opt_kp_wf};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::next_timeout_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_close;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::largest3;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::conn::cids_kept;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_table_stuck;
#[cfg(verus_keep_ghost)]
use super::apply::k_bytes;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::closed_with;
use quic::codes::{AEAD_LIMIT_REACHED, INTERNAL_ERROR};
use quic::key_phase::KeyPhase;
use quic::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use quic::{cid::LOCAL_CID_LEN, header::{rfc_header, SpecHeader}};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_pass_moved, lemma_passes_keep, lemma_passes_none, open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::protect::SpecRx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{pass_cx, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate};

verus! {

// ---- what the steps keep ---------------------------------------------------------------------------------------------

/// `qs_kp_inv`'s structural part: the keys of TLS's secrets, the key phase with the 1-RTT keys, its header protection keys theirs, its next phase
/// from `sec`; each level a packet may be built at has its keys.
pub open spec fn kp_held(v: SpecQuicServer) -> bool {
    &&& kp_slots(v)
    &&& keyed(v)
    &&& kp_logged(v.h3s.conn.v_out_log(), v.kp)
}

/// What the next pair is derived from: the keys, secrets and key phase held belong together.
pub open spec fn kp_paired(v: SpecQuicServer) -> bool {
    &&& v.kp is Some <==> v.keys[2] is Some
    &&& v.kp is Some <==> v.sec is Some
    &&& v.kp matches Some(k) ==> kp_inv(k) && hp_same(k.cur, v.keys[2]->Some_0) && k.next == keys_of_sec(
        v.sec->Some_0,
        k.cur,
    )
}

/// `kp_held` less the log of what was sent.
pub open spec fn kp_slots(v: SpecQuicServer) -> bool {
    &&& qs_slots_ok(v.keys, v.kp, v.sec, v.tls.wire)
    &&& v.kp is Some <==> v.keys[2] is Some
    &&& v.kp is Some <==> v.sec is Some
    &&& v.kp matches Some(k) ==> kp_inv(k) && hp_same(k.cur, v.keys[2]->Some_0) && k.next == keys_of_sec(
        v.sec->Some_0,
        k.cur,
    )
    &&& held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp)
    &&& gen_ok(v.log, v.kp, v.sec)
    &&& v.v_conn_spec().v_phase_spec() is Open && v.kp is None ==> !installed(v.log, Level::OneRtt)
}

/// And its packets and keys are the log's (`link_ok`).
pub open spec fn kp_ok(v: SpecQuicServer) -> bool {
    &&& kp_held(v)
    &&& link_ok(v)
}

/// What a connection keeps of the key phase between two calls, and AEAD_LIMIT_REACHED's converse.
pub open spec fn kp_pre(v: SpecQuicServer) -> bool {
    &&& kp_ok(v)
    &&& v.v_conn_spec().v_phase_spec() is Open ==> !rx_over(v.kp, v.failed_lh)
}

/// A step that opens and seals nothing: the key phase kept, forgotten (only on a connection no longer open), or
/// installed (only on an open one); the transport parameters TLS sends kept. Transitive (`lemma_kp_step_trans`).
pub open spec fn kp_step(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& n.tls.tp == o.tls.tp
    &&& kp_ok(o) ==> {
        &&& kp_ok(n)
        &&& n.failed_lh == o.failed_lh
        &&& !(o.v_conn_spec().v_phase_spec() is Open) ==> !(n.v_conn_spec().v_phase_spec() is Open)
        &&& o.kp is Some ==> (n.kp == o.kp && n.sec == o.sec && n.keys[2] == o.keys[2]) || (n.kp is None && !(
        n.v_conn_spec().v_phase_spec() is Open))
        &&& log_ext(o.log, n.log)
        &&& no_rx(o.log, n.log)
        &&& n.h3s.conn.v_frames_same(o.h3s.conn)
        &&& n.h3s.conn.v_pns_keyed(o.h3s.conn)
        &&& n.h3s.conn.rx_log == o.h3s.conn.rx_log
        &&& n.keys[0] == o.keys[0] || n.keys[0] is None
        &&& o.kp is None ==> n.kp is None || n.kp == Some(kp_at_install(n.keys[2]->Some_0, n.sec->Some_0))
            && !installed(o.log, Level::OneRtt) && one_rtt_from(n.log, n.keys[2]->Some_0, n.sec->Some_0)
        &&& o.kp is None && !(o.v_conn_spec().v_phase_spec() is Open) ==> n.kp is None
    }
}

/// A step that leaves the keys, the key phase, its secrets, the count, TLS and its log.
pub proof fn lemma_kp_same(o: SpecQuicServer, n: SpecQuicServer)
    requires
        n.kp == o.kp,
        n.sec == o.sec,
        n.keys == o.keys,
        n.tls == o.tls || secrets_kept(o.tls.wire, n.tls.wire),
        n.failed_lh == o.failed_lh,
        n.log == o.log,
        n.tls.cfg == o.tls.cfg,
        n.tls.tp == o.tls.tp,
        n.h3s.conn.v_frames_same(o.h3s.conn),
        n.h3s.conn.v_pns_keyed(o.h3s.conn),
        n.h3s.conn.rx_log == o.h3s.conn.rx_log,
        n.h3s.conn.v_out_log() == o.h3s.conn.v_out_log(),
        n.h3s.conn.hs.local_tp == o.h3s.conn.hs.local_tp,
        !(o.v_conn_spec().v_phase_spec() is Open) ==> !(n.v_conn_spec().v_phase_spec() is Open) && n.v_conn_spec().v_close_spec()
            == o.v_conn_spec().v_close_spec(),
        n.h3s.conn.v_live(PacketKind::Initial) ==> o.h3s.conn.v_live(PacketKind::Initial),
    ensures
        kp_step(o, n),
{
    reveal(secrets_kept);
    reveal(qs_slots_ok);
    lemma_ext_refl(o.log);
    lemma_no_rx_refl(o.log);
    if kp_ok(o) {
        lemma_taken_kept(n.h3s.conn, o.h3s.conn, o.log);
        lemma_keyed_kept(o, n);
    }
}

/// An entry of the log that installs nothing, and nothing else of the glue but TLS's handshake.
pub proof fn lemma_kp_logged(o: SpecQuicServer, n: SpecQuicServer, e: TlsCall)
    requires
        e is Fed || e is KeyChange || e is Sent,
        kp_ok(o) ==> may_follow(o.tls.cfg, o.tls.tp, o.log, e),
        n == (SpecQuicServer { log: o.log.push(e), tls: n.tls, ..o }),
        n.tls == o.tls || secrets_kept(o.tls.wire, n.tls.wire),
        n.tls.cfg == o.tls.cfg,
        n.tls.tp == o.tls.tp,
    ensures
        kp_step(o, n),
{
    hide(may_follow);
    reveal(secrets_kept);
    reveal(qs_slots_ok);
    lemma_other_kept(o.log, e, o.keys, o.tls.cfg, o.tls.tp);
    lemma_no_rx_push(o.log, e);
    if kp_ok(o) {
        lemma_link_tls(o, n, e);
        lemma_keyed_log(o, n);
    }
    if gen_ok(o.log, o.kp, o.sec) {
        lemma_gen_ext(o.log, n.log, o.kp, o.sec);
    }
    lemma_frames_refl(o.h3s.conn);
}

pub proof fn lemma_kp_step_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        kp_step(a, b),
        kp_step(b, c),
    ensures
        kp_step(a, c),
{
    if kp_ok(a) {
        super::events::lemma_frames_same_trans(c.h3s.conn, b.h3s.conn, a.h3s.conn);
        lemma_ext_trans(a.log, b.log, c.log);
        lemma_no_rx_trans(a.log, b.log, c.log);
        if installed(a.log, Level::OneRtt) {
            lemma_ext_installed(a.log, b.log, Level::OneRtt);
        }
        if a.kp is None && b.kp is Some && c.kp is Some {
            lemma_ext_from(b.log, c.log, b.keys[2]->Some_0, b.sec->Some_0);
        }
    }
}

pub proof fn lemma_frames_refl(c: quic::api_spec::conn_view::SpecConn)
    ensures
        c.v_frames_same(c),
        c.v_pns_keyed(c),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_frames_same(c, c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(c, c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keyed_same(c, c);
}

/// Without an install, no 1-RTT key phase.
pub proof fn lemma_no_phase(v: SpecQuicServer)
    requires
        !installed(v.log, Level::OneRtt),
    ensures
        kp_ok(v) ==> v.kp is None,
{
    if kp_ok(v) && v.kp is Some {
        reveal(held_ok);
        reveal(installed);
        let i = choose|i: int| #[trigger] installs(v.log, i, Level::OneRtt) && v.keys[2]->Some_0 == entry_keys(v.log[i]);
        assert(installs(v.log, i, Level::OneRtt));
    }
}

/// `kp_ok`'s slots when keys are only forgotten, the key phase with the 1-RTT keys.
pub proof fn lemma_slots_forget(o: SpecQuicServer, n: SpecQuicServer)
    requires
        qs_slots_ok(o.keys, o.kp, o.sec, o.tls.wire),
        n.keys[1] == o.keys[1] || n.keys[1] is None,
        n.keys[2] == o.keys[2] || n.keys[2] is None,
        n.kp is None || n.kp == o.kp && n.sec == o.sec,
        n.tls == o.tls || secrets_kept(o.tls.wire, n.tls.wire),
    ensures
        qs_slots_ok(n.keys, n.kp, n.sec, n.tls.wire),
{
    reveal(secrets_kept);
    reveal(qs_slots_ok);
}

/// No Handshake or 1-RTT key held.
pub proof fn lemma_slots_none(v: SpecQuicServer)
    requires
        v.keys[1] is None,
        v.keys[2] is None,
        v.kp is None,
    ensures
        qs_slots_ok(v.keys, v.kp, v.sec, v.tls.wire),
{
    reveal(qs_slots_ok);
}

/// The slots read the key phase's bit, keys and previous keys alone: a packet sealed or a timer run keeps them.
pub proof fn lemma_slots_sent(o: SpecQuicServer, n: SpecQuicServer)
    requires
        qs_slots_ok(o.keys, o.kp, o.sec, o.tls.wire),
        n.keys == o.keys,
        n.sec == o.sec,
        n.tls == o.tls,
        n.kp matches Some(k) ==> o.kp matches Some(k0) && k.gen == k0.gen && k.phase == k0.phase && k.cur == k0.cur && k.next == k0.next && (
        k.prev_rx is None || k.prev_rx == k0.prev_rx),
    ensures
        qs_slots_ok(n.keys, n.kp, n.sec, n.tls.wire),
{
    reveal(qs_slots_ok);
    if let Some(k) = n.kp {
        let s = o.tls.wire.ap->Some_0;
        let g = choose|g: nat| #[trigger] kp_gen(o.kp->Some_0, o.sec->Some_0, s, g);
        assert(kp_gen(k, o.sec->Some_0, s, g));
    }
}

/// The key phase installed with the 1-RTT keys is TLS's secrets', no update in.
proof fn lemma_gen_start(s: (Seq<u8>, Seq<u8>))
    ensures
        kp_gen(kp_at_install(pair_of_sec(s), sec_next(s)), sec_next(s), s, 0),
{
    reveal(keys_of_sec);
    reveal(pair_of_sec);
    reveal_with_fuel(sec_gen, 2);
    let p = pair_of_sec(s);
    assert(crate::keys::rfc_next_keys(s.0, p.rx.hp) == p.rx);
    assert(crate::keys::rfc_next_keys(s.1, p.tx.hp) == p.tx);
    assert(keys_of_sec(s, p) == p);
}

/// One key update on.
proof fn lemma_slot_next(a: SpecKeyPhase, b: SpecKeyPhase, sec: (Seq<u8>, Seq<u8>), s: (Seq<u8>, Seq<u8>), g: nat)
    requires
        kp_gen(a, sec, s, g),
        b.gen == a.gen + 1,
        b.phase != a.phase,
        b.cur == a.next,
        b.next == keys_of_sec(sec_next(sec), pair_of_sec(s)),
        b.prev_rx == Some(a.cur.rx),
    ensures
        kp_gen(b, sec_next(sec), s, g + 1),
{
    reveal_with_fuel(sec_gen, 2);
    assert(sec_gen(s, g + 2) == sec_next(sec_gen(s, g + 1)));
}

/// `kp_ok`'s slots when TLS's Handshake keys are installed.
pub proof fn lemma_slots_hs(o: SpecQuicServer, n: SpecQuicServer, s: (Seq<u8>, Seq<u8>))
    requires
        qs_slots_ok(o.keys, o.kp, o.sec, o.tls.wire),
        n.tls == o.tls,
        n.tls.wire.hs == Some(s),
        n.keys[1] == Some(pair_of_sec(s)),
        n.keys[2] == o.keys[2],
        n.kp == o.kp,
        n.sec == o.sec,
    ensures
        qs_slots_ok(n.keys, n.kp, n.sec, n.tls.wire),
{
    hide(kp_gen);
    reveal(qs_slots_ok);
}

/// `kp_ok`'s slots when TLS's 1-RTT keys are installed.
pub proof fn lemma_slots_ap(o: SpecQuicServer, n: SpecQuicServer, s: (Seq<u8>, Seq<u8>))
    requires
        qs_slots_ok(o.keys, o.kp, o.sec, o.tls.wire),
        n.tls == o.tls,
        n.tls.wire.ap == Some(s),
        n.keys[1] == o.keys[1],
        n.keys[2] == Some(pair_of_sec(s)),
        n.sec == Some(sec_next(s)),
        n.kp == Some(kp_at_install(pair_of_sec(s), sec_next(s))),
    ensures
        qs_slots_ok(n.keys, n.kp, n.sec, n.tls.wire),
{
    hide(kp_gen);
    hide(kp_at_install);
    reveal(qs_slots_ok);
    lemma_gen_start(s);
    assert(kp_gen(n.kp->Some_0, n.sec->Some_0, n.tls.wire.ap->Some_0, 0));
}

/// `kp_step` is `qs_kp_glue`.
pub proof fn lemma_kp_step_glue(o: SpecQuicServer, n: SpecQuicServer)
    requires
        kp_ok(o),
        kp_step(o, n),
    ensures
        qs_kp_glue(o, n),
        kp_ok(n),
{
}

/// `kp_step` keeps `kp_pre`.
pub proof fn lemma_kp_step_pre(o: SpecQuicServer, n: SpecQuicServer)
    requires
        kp_pre(o),
        kp_step(o, n),
    ensures
        kp_pre(n),
{
    if n.v_conn_spec().v_phase_spec() is Open && o.kp is None && n.kp is Some {
        assert(rx_failed(n.kp, n.failed_lh) == rx_failed(o.kp, o.failed_lh));
    }
}

/// The invariant's key-phase part, at a call's end.
pub proof fn lemma_kp_inv_of(v: SpecQuicServer)
    requires
        kp_pre(v),
        qsg_keys_ok(v),
        conn_inv(v.h3s.conn),
    ensures
        qs_kp_inv(v),
{
    if v.h3s.conn.v_live(PacketKind::OneRtt) {
        assert(!v.h3s.conn.v_live(PacketKind::Initial) && !v.h3s.conn.v_live(PacketKind::Handshake));
    }
}

/// The same of the glue's closes before a poll.
/// What the callers' frame lemmas read of the glue's close, the AEAD_LIMIT_REACHED step or the one before a poll: no CID, the
/// paths kept, the CRYPTO state.
pub proof fn lemma_aead_close_kept(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now) || qs_poll_close(o, n, now),
    ensures
        cids_kept(o.h3s.conn, n.h3s.conn),
        v_fed_kept(n.h3s.conn, o.h3s.conn),
        n.stash == o.stash,
        n.keys == o.keys,
{
    reveal(quic::api_spec::conn_paths::v_armed);
    reveal(quic::api_spec::conn_paths::v_due);
    if qs_poll_close(o, n, now) && conn_table_stuck(o.h3s.conn) && !qs_close_due(o, now) {
        super::apply::lemma_close_step(o.h3s.conn, n.h3s.conn, INTERNAL_ERROR, now);
        quic::api_spec::conn_vocab::trans::lemma_keeps_later_crypto_kept(n.h3s.conn, o.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(n.h3s.conn, o.h3s.conn);
    } else if qs_close_due(o, now) && o.h3s.conn.v_phase_spec() is Open {
        super::apply::lemma_close_step(o.h3s.conn, n.h3s.conn, AEAD_LIMIT_REACHED, now);
        quic::api_spec::conn_vocab::trans::lemma_keeps_later_crypto_kept(n.h3s.conn, o.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(n.h3s.conn, o.h3s.conn);
    } else {
        lemma_kept_refl(o.h3s.conn);
        lemma_kept_elim(o.h3s.conn, o.h3s.conn);
    }
}

/// The earlier of the glue's deadline `a` and the key phase's `d` (`next_timeout`'s choice while not Closed).
pub open spec fn earlier(a: Option<u64>, d: Option<u64>) -> Option<u64> {
    match (a, d) {
        (Some(x), Some(y)) => Some(if x <= y {
            x
        } else {
            y
        }),
        (None, _) => d,
        (_, None) => a,
    }
}

pub proof fn lemma_next_timeout_kp(v: SpecQuicServer, a: Option<u64>, r: Option<u64>)
    requires
        next_timeout_ok(v.v_conn_spec(), a),
        r == if v.v_conn_spec().v_phase_spec() is Closed {
            a
        } else {
            earlier(a, qs_kp_deadline(v))
        },
    ensures
        qs_next_timeout_kp(v, r),
{
    let c = v.v_conn_spec();
    let kd = qs_kp_deadline(v);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timers_cover(c, a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timers_cover(c, r);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    assert(c.v_timers_cover(r));
    assert(c.v_rec_armed(r));
}

/// With no key phase the pipeline's passes read nothing of `nn` either.
#[verifier::spinoff_prover]
proof fn lemma_pipe_nn(w: PassCx, w2: PassCx, c0: SpecConn, rx: SpecRx, f: nat, c2: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_receive_rx(w, c0, rx, None, f, c2, kp1, f1),
        w2 == (PassCx { nn: w2.nn, ..w }),
    ensures
        pipe_receive_rx(w2, c0, rx, None, f, c2, kp1, f1),
{
    hide(conn_step_on_datagram);
    hide(conn_step_on_reset_candidate);
    hide(conn_inv);
    hide(passes);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, rx, None, f, m, c1, c2, kp1, f1);
    lemma_passes_none(w, w2, m, rx.end, f, c1, kp1, f1);
    assert(pipe_mid(w2, c0, rx, None, f, m, c1, c2, kp1, f1));
}

/// With no key phase the walk reads nothing of `nn`: the step holds for any pair (`qs_nn` is arbitrary then).
#[verifier::spinoff_prover]
pub proof fn lemma_receive_nn(
    o: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    nn: SpecKeyPair,
    nn2: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
)
    requires
        h3s_step_receive_kp(o, keys, None, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        h3s_step_receive_kp(o, keys, None, f, nn2, d, path, now, rand, n, kp1, f1),
{
    reveal(h3s_step_receive_kp);
    let pto = o.conn.v_pto_spec();
    let ks = rx_keys(keys, quic::api_spec::pipe_step::opens_1rtt(o.conn));
    lemma_open_datagram_kp_none_eq(d, ks, f, largest3(o.conn), nn, now, pto, nn2, now, pto);
    lemma_rx_moved(d, ks, None, f, largest3(o.conn), nn, now, pto);
    let rx = rx_of_kp(o.conn, keys, None, f, nn, d, now);
    let w = pass_cx(o.conn, keys, nn, d, path, now, rand);
    let w2 = pass_cx(o.conn, keys, nn2, d, path, now, rand);
    lemma_pipe_nn(w, w2, o.conn, rx.0, rx.2, n.conn, kp1, f1);
}

#[verifier::spinoff_prover]
pub proof fn lemma_refeed_nn(
    o: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    nn: SpecKeyPair,
    nn2: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
)
    requires
        h3s_step_refeed_kp(o, keys, None, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        h3s_step_refeed_kp(o, keys, None, f, nn2, d, path, now, rand, n, kp1, f1),
{
    reveal(h3s_step_refeed_kp);
    let ks = rx_keys(seq![None, None, keys[2]], quic::api_spec::pipe_step::opens_1rtt(o.conn));
    lemma_open_datagram_kp_none_eq(d, ks, f, largest3(o.conn), nn, now, o.conn.v_pto_spec(), nn2, now,
        o.conn.v_pto_spec());
}

/// What a datagram left of the levels and of what each needs keys for (`lemma_keyed_rx`'s premises).
pub open spec fn rx_keyed(s0: SpecQuicServer, s1: SpecQuicServer) -> bool {
    let (c, o) = (s1.h3s.conn, s0.h3s.conn);
    &&& sends(c) ==> sends(o)
    &&& c.v_phase_spec() is Open ==> o.v_phase_spec() is Open
    &&& o.v_phase_spec() is Closing ==> o.v_closes() <= c.v_closes()
    &&& c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial)
    &&& c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake)
    &&& c.v_live(PacketKind::OneRtt) ==> o.v_live(PacketKind::OneRtt)
    &&& s0.keys[1] is None ==> hs_none_kept(c, o)
}

#[verifier::spinoff_prover]
proof fn lemma_receive_conn(s0: SpecQuicServer, s1: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        s0.keys.len() == 3,
        h3s_step_receive_kp(s0.h3s, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        rx_keyed(s0, s1),
{
    hide(rx_of_kp);
    hide(pipe_receive_rx);
    reveal(h3s_step_receive_kp);
    super::pipe::lemma_pipe_step(s0.h3s.conn, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s.conn, s1.kp, s1.failed_lh);
    lemma_keyed_of_kept(s0, s1, super::pipe::dgram_g(d));
}

/// `rx_keyed` from what the connection kept: apart, for the rlimit.
#[verifier::spinoff_prover]
proof fn lemma_keyed_of_kept(s0: SpecQuicServer, s1: SpecQuicServer, g: nat)
    requires
        s1.h3s.conn.v_crypto_kept_g(s0.h3s.conn, g),
        s0.keys[1] is None ==> crate::api_spec::qs_keyed::hs_none_kept(s1.h3s.conn, s0.h3s.conn),
        crate::qsg::inv::done_kept(s1.h3s.conn, s0.h3s.conn),
        crate::qsg::inv::tp_base(s1.h3s.conn, s0.h3s.conn),
    ensures
        rx_keyed(s0, s1),
{
    super::pipe::lemma_kept_g_elim(s1.h3s.conn, s0.h3s.conn, g);
}

pub(super) proof fn lemma_refeed_conn(s0: SpecQuicServer, s1: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(s0.h3s, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        rx_keyed(s0, s1),
{
    hide(refeed_kp_step);
    reveal(h3s_step_refeed_kp);
    super::pipe::lemma_refeed_pipe(s0.h3s.conn, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s.conn, s1.kp, s1.failed_lh);
    super::pipe::lemma_kept_g_elim(s1.h3s.conn, s0.h3s.conn, super::pipe::dgram_g(d));
}

/// The passes behind the first in error move the key phase at most that one phase too.
#[verifier::spinoff_prover]
proof fn lemma_passes_kp_moved(w: PassCx, m: SpecConn, off: nat, a: Option<SpecKeyPhase>, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        kp_moved(a, kp, w.nn),
    ensures
        kp_moved(a, kp1, w.nn),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(pass_at);
    if pass_due(w, m, off, kp, f) {
        let r = open_next_kp(w, off, kp, f);
        lemma_unprotect_moved(w.d.skip(off as int), w.keys, a, kp, f, w.largest, w.nn, w.now, w.pto);
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_kp_moved(w, m, r.4, a, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_passes_kp_moved(w, b, r.4, a, r.2, r.3, n, kp1, f1);
        }
    }
}

/// `lemma_passes_kp_moved` from the pipeline's middle states.
#[verifier::spinoff_prover]
proof fn lemma_pipe_passes_kp(w: PassCx, c0: SpecConn, rx: SpecRx, a: Option<SpecKeyPhase>, kp: Option<SpecKeyPhase>, f: nat, c2: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_receive_rx(w, c0, rx, kp, f, c2, kp1, f1),
        kp_moved(a, kp, w.nn),
    ensures
        kp_moved(a, kp1, w.nn),
{
    hide(conn_step_on_datagram);
    hide(conn_step_on_reset_candidate);
    hide(conn_inv);
    hide(passes);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1);
    lemma_passes_kp_moved(w, m, rx.end, a, kp, f, c1, kp1, f1);
}

/// The pipeline sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_pipe_out(w: PassCx, c0: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, c2: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_receive_rx(w, c0, rx, kp, f, c2, kp1, f1),
    ensures
        c2.v_out_log() == c0.v_out_log(),
{
    hide(passes);
    hide(conn_inv);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1);
    assert(m.v_out_log() == c0.v_out_log());
    let inv = |x: SpecConn| x.v_out_log() == c0.v_out_log();
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        lemma_pass_moved(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, rx.end, kp, f, c1, kp1, f1, inv);
}

/// The whole datagram, every pass: the key phase moves at most one phase.
#[verifier::spinoff_prover]
pub proof fn lemma_received_kp(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair,
    d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        kp_moved(kp, kp1, nn),
        n.conn.v_out_log() == o.conn.v_out_log(),
{
    hide(rfc_open_datagram_kp);
    hide(pipe_receive_rx);
    reveal(h3s_step_receive_kp);
    lemma_rx_moved(d, rx_keys(keys, quic::api_spec::pipe_step::opens_1rtt(o.conn)), kp, f, largest3(o.conn), nn, now, o.conn.v_pto_spec());
    let rx = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
    let w = pass_cx(o.conn, keys, nn, d, path, now, rand);
    lemma_pipe_out(w, o.conn, rx.0, rx.1, rx.2, n.conn, kp1, f1);
    lemma_pipe_passes_kp(w, o.conn, rx.0, kp, rx.1, rx.2, n.conn, kp1, f1);
}

/// The pipeline's step keeps `kp_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_ok(s0: SpecQuicServer, s1: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId,
    now: u64, rand: Seq<u8>)
    requires
        kp_held(s0),
        s0.keys.len() == 3,
        s1.kp matches Some(k) ==> kp_inv(k),
        s0.kp is Some ==> nn == qs_nn(s0),
        h3s_step_receive_kp(s0.h3s, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        s1.keys == s0.keys,
        s1.tls == s0.tls,
        s1.sec == sec_after(s0.kp, s1.kp, s0.sec),
        s1.log == s0.log,
        !(s0.v_conn_spec().v_phase_spec() is Open) ==> !(s1.v_conn_spec().v_phase_spec() is Open),
    ensures
        kp_held(s1),
{
    lemma_received_kp(s0.h3s, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh);
    lemma_receive_conn(s0, s1, nn, d, path, now, rand);
    lemma_keyed_rx(s0, s1);
    lemma_moved_ok(s0, s1, nn);
}

/// The refeed's step keeps `kp_ok`.
pub proof fn lemma_refeed_ok(s0: SpecQuicServer, s1: SpecQuicServer, nn: SpecKeyPair, d: Seq<u8>, path: PathId,
    now: u64, rand: Seq<u8>)
    requires
        kp_held(s0),
        s1.kp matches Some(k) ==> kp_inv(k),
        s0.kp is Some ==> nn == qs_nn(s0),
        h3s_step_refeed_kp(s0.h3s, s0.keys, s0.kp, s0.failed_lh, nn, d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        s1.keys == s0.keys,
        s1.tls == s0.tls,
        s1.sec == sec_after(s0.kp, s1.kp, s0.sec),
        s1.log == s0.log,
        !(s0.v_conn_spec().v_phase_spec() is Open) ==> !(s1.v_conn_spec().v_phase_spec() is Open),
    ensures
        kp_held(s1),
{
    reveal(h3s_step_refeed_kp);
    let k1 = seq![None, None, s0.keys[2]];
    lemma_rx_moved(d, rx_keys(k1, quic::api_spec::pipe_step::opens_1rtt(s0.h3s.conn)), s0.kp, s0.failed_lh,
        largest3(s0.h3s.conn), nn, now, s0.h3s.conn.v_pto_spec());
    assert(kp_moved(s0.kp, s0.kp, nn));
    lemma_refeed_conn(s0, s1, nn, d, path, now, rand);
    lemma_keyed_rx(s0, s1);
    lemma_moved_ok(s0, s1, nn);
}

// ---- the walk --------------------------------------------------------------------------------------------------------

/// One datagram's key phase `b` from `a` (at most one rotation: a second is KEY_UPDATE_ERROR, §6.2).
pub open spec fn kp_moved(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, nn: SpecKeyPair) -> bool {
    match a {
        None => b is None,
        Some(a) => b matches Some(b) && a.rx.is_prefix_of(b.rx) && {
            ||| b.phase == a.phase && b.gen == a.gen && b.tx == a.tx && b.cur == a.cur && b.next == a.next && b.sent == a.sent
                && b.prev_rx == a.prev_rx
            ||| b.phase != a.phase && b.gen == a.gen + 1 && b.tx == a.tx && b.cur == a.next && b.next == nn && b.sent == 0 && b.unacked_update is Some
                && b.prev_rx == Some(a.cur.rx)
        },
    }
}

proof fn lemma_moved_step(
    a: SpecKeyPhase,
    b: SpecKeyPhase,
    r: Option<(u64, Result<Seq<quic::frame::SpecFrame>, u64>, KeySel)>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        kp_moved(Some(a), Some(b), nn),
    ensures
        kp_moved(Some(a), Some(kp_rx_next(b, r, nn, now, pto)), nn),
{
    let n = kp_rx_next(b, r, nn, now, pto);
    assert(a.rx =~= n.rx.subrange(0, a.rx.len() as int)) by {
        assert(a.rx =~= b.rx.subrange(0, a.rx.len() as int));
    }
}

/// `lemma_unprotect_moved` on one packet, its header read.
#[verifier::spinoff_prover]
proof fn lemma_unprotect_at_moved(
    b: Seq<u8>,
    kind: PacketKind,
    dcid: Seq<u8>,
    scid: Seq<u8>,
    token: Seq<u8>,
    pn_offset: nat,
    keys: Seq<Option<SpecKeyPair>>,
    a: Option<SpecKeyPhase>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        kp_moved(a, kp, nn),
    ensures
        kp_moved(a, rfc_unprotect_at_kp(b, kind, dcid, scid, token, pn_offset, keys, kp, f, largest, nn, now, pto).1, nn),
        rfc_unprotect_at_kp(b, kind, dcid, scid, token, pn_offset, keys, kp, f, largest, nn, now, pto).2 <= f + 1,
{
    hide(quic::protect::rfc_open);
    hide(rfc_open_1rtt);
    hide(kp_rx_next);
    if kp is Some && a is Some {
        assert forall|r: Option<(u64, Result<Seq<quic::frame::SpecFrame>, u64>, KeySel)>| true implies kp_moved(
            a,
            Some(#[trigger] kp_rx_next(kp->Some_0, r, nn, now, pto)),
            nn,
        ) by {
            lemma_moved_step(a->Some_0, kp->Some_0, r, nn, now, pto);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unprotect_moved(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    a: Option<SpecKeyPhase>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        kp_moved(a, kp, nn),
    ensures
        kp_moved(a, rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).1, nn),
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).2 <= f + 1,
{
    match rfc_header(b, LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
            let k = if ty is Initial {
                PacketKind::Initial
            } else {
                PacketKind::Handshake
            };
            let c = b.take(packet_end as int);
            lemma_unprotect_at_moved(c, k, dcid, scid, token, pn_offset, keys, a, kp, f, largest, nn, now, pto);
        },
        Some(SpecHeader::Short { dcid, pn_offset }) => {
            let (k, e) = (PacketKind::OneRtt, Seq::empty());
            lemma_unprotect_at_moved(b, k, dcid, e, e, pn_offset, keys, a, kp, f, largest, nn, now, pto);
        },
        _ => {},
    }
}

proof fn lemma_walk_moved(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    a: Option<SpecKeyPhase>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        kp_moved(a, kp, nn),
    ensures
        kp_moved(a, open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).2, nn),
        open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).3 <= f + (if off < d.len() {
            d.len() - off
        } else {
            0
        }),
    decreases d.len() - off,
{
    if off < d.len() && !rx_over(kp, f) {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        lemma_unprotect_moved(b, keys, a, kp, f, largest, nn, now, pto);
        let n = quic::protect::walk_step(d.skip(off as int), u.0).1;
        if !(n == 0 || off + n > d.len()) {
            lemma_walk_moved(d, off + n, keys, a, u.1, u.2, largest, nn, now, pto);
        }
    }
}

/// The datagram's walk: the key phase moves at most one phase, the failed count by at most its bytes.
pub proof fn lemma_rx_moved(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        kp_moved(kp, rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).1, nn),
        rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).2 <= f + d.len(),
{
    assert(kp_moved(kp, kp, nn));
    lemma_walk_moved(d, 0, keys, kp, kp, f, largest, nn, now, pto);
}

/// A walk keeps `kp_ok`, the secrets one phase on when the phase bit flipped.
pub proof fn lemma_keys_hp(s: (Seq<u8>, Seq<u8>), a: SpecKeyPair, b: SpecKeyPair)
    requires
        hp_same(a, b),
    ensures
        keys_of_sec(s, a) == keys_of_sec(s, b),
        hp_same(a, keys_of_sec(s, b)),
{
    reveal(keys_of_sec);
}

/// `lemma_moved_ok`'s slots.
proof fn lemma_moved_slots(s0: SpecQuicServer, s1: SpecQuicServer, nn: SpecKeyPair)
    requires
        kp_held(s0),
        kp_shifted(s0.kp, s1.kp, nn),
        s0.kp is Some,
        nn == qs_nn(s0),
        s1.keys == s0.keys,
        s1.tls == s0.tls,
        s1.sec == sec_after(s0.kp, s1.kp, s0.sec),
    ensures
        qs_slots_ok(s1.keys, s1.kp, s1.sec, s1.tls.wire),
{
    hide(kp_gen);
    let (a, b, sec) = (s0.kp->Some_0, s1.kp->Some_0, s0.sec->Some_0);
    if b.phase == a.phase {
        lemma_slots_sent(s0, s1);
    } else {
        reveal(qs_slots_ok);
        let s = s0.tls.wire.ap->Some_0;
        let g = choose|g: nat| #[trigger] kp_gen(a, sec, s, g);
        lemma_keys_hp(sec_next(sec), a.cur, pair_of_sec(s));
        lemma_slot_next(a, b, sec, s, g);
        assert(kp_gen(s1.kp->Some_0, s1.sec->Some_0, s1.tls.wire.ap->Some_0, g + 1));
    }
}

/// A step of the key phase keeps `kp_ok`.
pub proof fn lemma_moved_ok(s0: SpecQuicServer, s1: SpecQuicServer, nn: SpecKeyPair)
    requires
        kp_held(s0),
        kp_shifted(s0.kp, s1.kp, nn),
        s0.kp is Some ==> nn == qs_nn(s0),
        s1.kp matches Some(k) ==> kp_inv(k),
        s1.keys == s0.keys,
        s1.tls == s0.tls,
        s1.sec == sec_after(s0.kp, s1.kp, s0.sec),
        s1.log == s0.log,
        !(s0.v_conn_spec().v_phase_spec() is Open) ==> !(s1.v_conn_spec().v_phase_spec() is Open),
        s1.h3s.conn.v_out_log() == s0.h3s.conn.v_out_log(),
        keyed(s1),
    ensures
        kp_held(s1),
{
    lemma_logged_same(s0.h3s.conn.v_out_log(), s0.kp, s1.kp);
    if s0.kp is Some {
        let (a, b, sec) = (s0.kp->Some_0, s1.kp->Some_0, s0.sec->Some_0);
        lemma_keys_hp(sec, a.cur, s0.keys[2]->Some_0);
        lemma_keys_hp(sec_next(sec), a.cur, b.cur);
        lemma_moved_slots(s0, s1, nn);
    } else {
        reveal(qs_slots_ok);
    }
    lemma_gen_moved(s0.log, s0.kp, s1.kp, s0.sec);
}

/// Each packet of a datagram takes at least a byte.
pub proof fn lemma_packets_count(ps: Seq<quic::datagram::SpecOutPacket>)
    ensures
        ps.len() <= quic::datagram::packets_len(ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_packets_count(ps.drop_last());
    }
}

/// The seal moves only the send counters: the keys, the phase and the failed count stay.
pub proof fn lemma_protect_keyed_keeps(ps: Seq<quic::datagram::SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    ensures
        ({
            let n = protect_keyed_kp(ps, keys, k).1;
            n.gen == k.gen && n.cur == k.cur && n.next == k.next && n.phase == k.phase && n.failed == k.failed && n.prev_rx == k.prev_rx
                && n.prev_until == k.prev_until && n.first_rx == k.first_rx && n.top == k.top && n.top_prev == k.top_prev && n.top_older == k.top_older
        }),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_protect_keyed_keeps(ps.drop_last(), keys, k);
    }
}

pub proof fn lemma_protect_keeps(d: quic::datagram::SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>)
    ensures
        ({
            let n = rfc_protect_datagram_kp(d, keys, kp).1;
            &&& n is Some <==> kp is Some
            &&& kp matches Some(k) ==> n matches Some(m) && m.gen == k.gen && m.cur == k.cur && m.next == k.next && m.phase == k.phase
                && m.failed == k.failed && m.prev_rx == k.prev_rx && m.prev_until == k.prev_until
                && m.first_rx == k.first_rx && m.top == k.top && m.top_prev == k.top_prev && m.top_older == k.top_older
        }),
{
    if let Some(k) = kp {
        lemma_protect_keyed_keeps(d.packets, keys, k);
    }
}

// ---- forgetting (RFC 8446 §6, tr-43) ----------------------------------------------------------------------------------

/// A key slot emptied, its keys zeroed first.
pub(super) fn forget_pair(k: &mut Option<KeyPair>)
    ensures
        *final(k) is None,
    opens_invariants none
    no_unwind
{
    if let Some(p) = k {
        p.wipe();
        assert(p@.rx.key == zeroed(16) && p@.tx.key == zeroed(16));
    }
    *k = None;
}

/// The 1-RTT secrets forgotten, zeroed first.
pub(super) fn forget_sec(k: &mut Option<([u8; 32], [u8; 32])>)
    ensures
        *final(k) is None,
    opens_invariants none
    no_unwind
{
    if let Some(p) = k {
        wipe32(&mut p.0);
        wipe32(&mut p.1);
        assert(p.0@ == zeroed(32) && p.1@ == zeroed(32));
    }
    *k = None;
}

// ---- exec ------------------------------------------------------------------------------------------------------------

/// `next_pair`'s and `install_kp`'s key derivations.
pub open spec fn x_kp_keys() -> nat {
    2 * x_next_secret() + 2 * x_packet_keys()
}

/// The next phase's secrets and keys from `client`'s and `server`'s, the header protection keys `cur`'s (§6.1).
pub(super) fn derive_next(client: &[u8; 32], server: &[u8; 32], cur: &KeyPair, Tracked(b): Tracked<&mut Budget>) -> (r: (
    ([u8; 32], [u8; 32]),
    KeyPair,
))
    requires
        old(b).n() >= x_kp_keys(),
    ensures
        (r.0.0@, r.0.1@) == sec_next((client@, server@)),
        r.1@ == keys_of_sec((r.0.0@, r.0.1@), cur@),
        hp_same(cur@, r.1@),
        old(b).n() - final(b).n() <= x_kp_keys(),
        final(b).asked() <= old(b).asked(),
{
    proof {
        reveal(sec_next);
        reveal(keys_of_sec);
    }
    let c = next_secret(client, Tracked(b));
    let s = next_secret(server, Tracked(b));
    let rx = next_keys(&c, &cur.rx.hp, Tracked(b));
    let tx = next_keys(&s, &cur.tx.hp, Tracked(b));
    ((c, s), KeyPair { rx, tx })
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// The keys of the phase after next (`qs_nn`) when the key phase exists; any pair otherwise (unused then).
    pub(super) fn next_pair(&self, Tracked(b): Tracked<&mut Budget>) -> (nn: KeyPair)
        requires
            kp_paired(self.view()),
            opt_kp_wf(self.kp),
            old(b).n() >= x_kp_keys(),
        ensures
            self.view().kp matches Some(k) ==> nn@ == qs_nn(self.view()) && hp_same(k.next, nn@),
            old(b).n() - final(b).n() <= x_kp_keys(),
            final(b).asked() <= old(b).asked(),
    {
        match (&self.sec, &self.keys[2]) {
            (Some((c, s)), Some(k)) => {
                proof {
                    assert(self.keys.deep_view()[2] == self.keys@[2].deep_view());
                }
                let (mut sn, nn) = derive_next(c, s, k, Tracked(b));
                proof {
                    if let Some(x) = self.view().kp {
                        lemma_keys_hp(sec_next(self.view().sec->Some_0), x.cur, self.view().keys[2]->Some_0);
                        lemma_keys_hp(self.view().sec->Some_0, x.cur, x.cur);
                    }
                    assert(sec_next(self.view().sec->Some_0) == (sn.0@, sn.1@));
                }
                wipe32(&mut sn.0);
                wipe32(&mut sn.1);
                assert(sn.0@ == zeroed(32) && sn.1@ == zeroed(32));
                nn
            },
            _ => {
                proof {
                    assert(self.keys.deep_view()[2] == self.keys@[2].deep_view());
                }
                let z = PacketKeys { key: [0u8; 16], iv: [0u8; 12], hp: [0u8; 16] };
                KeyPair { rx: z, tx: z }
            },
        }
    }

    /// The key phase's bit, to tell a rotation by (`advance_sec`).
    pub(super) fn kp_phase(&self) -> (r: Option<bool>)
        requires
            opt_kp_wf(self.kp),
        ensures
            r == match self.view().kp {
                Some(k) => Some(k.phase),
                None => None::<bool>,
            },
    {
        match &self.kp {
            Some(k) => Some(k.phase()),
            None => None,
        }
    }

    /// The secrets one phase on when the phase bit flipped from `p0` (`sec_after`).
    pub(super) fn advance_sec(&mut self, p0: Option<bool>, Ghost(k0): Ghost<Option<SpecKeyPhase>>, Tracked(b): Tracked<
        &mut Budget,
    >)
        requires
            opt_kp_wf(old(self).kp),
            p0 == match k0 {
                Some(k) => Some(k.phase),
                None => None::<bool>,
            },
            old(b).n() >= 2 * x_next_secret(),
        ensures
            *final(self) == (QuicServerG { sec: final(self).sec, ..*old(self) }),
            final(self).view() == (SpecQuicServer {
                sec: sec_after(k0, old(self).view().kp, old(self).view().sec),
                ..old(self).view()
            }),
            old(b).n() - final(b).n() <= 2 * x_next_secret(),
            final(b).asked() <= old(b).asked(),
    {
        let flipped = match (&self.kp, p0) {
            (Some(k), Some(p)) => k.phase() != p,
            _ => false,
        };
        if flipped {
            proof {
                reveal(sec_next);
            }
            if let Some(p) = &mut self.sec {
                // the next generation overwrites this one in place; the copies it is made in are zeroed
                let mut cn = next_secret(&p.0, Tracked(b));
                let mut sn = next_secret(&p.1, Tracked(b));
                p.0 = cn;
                p.1 = sn;
                wipe32(&mut cn);
                wipe32(&mut sn);
                assert(cn@ == zeroed(32) && sn@ == zeroed(32));
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
    //# If the total number of received packets that fail
    //# authentication within the connection, across all keys, exceeds the
    //# integrity limit for the selected AEAD, the endpoint MUST immediately
    //# close the connection with a connection error of type
    //# AEAD_LIMIT_REACHED and not process any more packets.
    /// AEAD_LIMIT_REACHED when due on an open connection (`qs_aead_close`).
    #[verifier::spinoff_prover]
    pub(super) fn aead_close(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            opt_kp_wf(old(self).kp),
            qsg_core_ok(old(self).view()),
            kp_ok(old(self).view()),
            old(b).n() >= k_bytes(0) + 3 * k_h3s(),
        ensures
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            *final(self) == (QuicServerG { s: final(self).s, ..*old(self) }),
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, ..old(self).view() }),
            qs_aead_close(old(self).view(), final(self).view(), now),
            qsg_core_ok(final(self).view()),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            kp_step(old(self).view(), final(self).view()),
            kp_pre(final(self).view()),
            old(b).n() - final(b).n() <= k_bytes(0) + 3 * k_h3s(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
            // Where nothing was due it left room for the close of `poll_close`'s other ground.
            !(qs_close_due(old(self).view(), now) && old(self).view().h3s.conn.v_phase_spec() is Open) ==> old(b).n() - final(b).n() <= 3 * k_h3s()
                && final(b).asked() <= old(b).asked(),
    {
        proof {
            reveal(quic::api_spec::conn_paths::v_armed);
            reveal(quic::api_spec::conn_paths::v_due);
        }
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            quic::api::cost::lemma_conn_cost_values();
        }
        let (confirmed, acked, _pto) = self.s.kp_inputs(Tracked(b));
        let due = match &self.kp {
            Some(k) => {
                proof {
                    k.lemma_wf();
                }
                let f = k.failed();
                let t = if self.failed_lh > u64::MAX - f {
                    u64::MAX
                } else {
                    self.failed_lh + f
                };
                t > 0x10_0000_0000_0000 || k.close_due(confirmed, acked, now, Tracked(b))
            },
            None => self.failed_lh > 0x10_0000_0000_0000,
        };
        assert(due == qs_close_due(v0, now));
        let ph = self.s.phase(Tracked(b));
        if due && matches!(ph, Phase::Open) {
            let e: [u8; 0] = [];
            proof {
                super::gen_why::lemma_gen_told(v0, now);
            }
            self.s.close(AEAD_LIMIT_REACHED, false, &e, now, Tracked(b));
            proof {
                self.s.lemma_wf();
                assert(e@ =~= Seq::<u8>::empty());
                super::apply::lemma_close_step(v0.h3s.conn, self.view().h3s.conn, AEAD_LIMIT_REACHED, now);
                lemma_core_kept(v0, self.view());
                lemma_kp_same(v0, self.view());
            }
        } else {
            proof {
                lemma_kept_refl(v0.h3s.conn);
                assert(v_fed_kept(v0.h3s.conn, v0.h3s.conn)) by {
                    lemma_kept_elim(v0.h3s.conn, v0.h3s.conn);
                }
                lemma_kp_same(v0, self.view());
            }
        }
    }

    /// The glue's closes before a poll (`qs_poll_close`): the AEAD limits', else a full table of packets sent with a PATH_RESPONSE
    /// or HANDSHAKE_DONE owed.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
    //# INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
    //# and cannot continue with the connection.
    #[verifier::spinoff_prover]
    pub(super) fn poll_close(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            opt_kp_wf(old(self).kp),
            qsg_core_ok(old(self).view()),
            kp_ok(old(self).view()),
            old(b).n() >= k_bytes(0) + 3 * k_h3s(),
        ensures
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            *final(self) == (QuicServerG { s: final(self).s, ..*old(self) }),
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, ..old(self).view() }),
            qs_poll_close(old(self).view(), final(self).view(), now),
            qsg_core_ok(final(self).view()),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_crypto_kept(old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            kp_step(old(self).view(), final(self).view()),
            kp_pre(final(self).view()),
            old(b).n() - final(b).n() <= k_bytes(0) + 3 * k_h3s(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        self.aead_close(now, Tracked(b));
        let ghost v1 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            quic::api::cost::lemma_conn_cost_values();
        }
        if self.s.table_stuck(Tracked(b)) {
            // the AEAD limits' close would have left the connection closing
            proof {
                assert(v1 == v0) by {
                    if qs_close_due(v0, now) && v0.h3s.conn.v_phase_spec() is Open {
                        super::apply::lemma_close_step(v0.h3s.conn, v1.h3s.conn, AEAD_LIMIT_REACHED, now);
                    }
                }
                super::gen_why::lemma_gen_told(v0, now);
            }
            let e: [u8; 0] = [];
            self.s.close(INTERNAL_ERROR, false, &e, now, Tracked(b));
            proof {
                self.s.lemma_wf();
                assert(e@ =~= Seq::<u8>::empty());
                super::apply::lemma_close_step(v0.h3s.conn, self.view().h3s.conn, INTERNAL_ERROR, now);
                lemma_aead_close_kept(v0, self.view(), now);
                lemma_core_kept(v0, self.view());
                lemma_kp_same(v0, self.view());
            }
        }
    }
}

} // verus!

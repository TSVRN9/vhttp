//! RFC 9001 §5.5, §6.1, §6.4 over a connection's life: every `QuicServerApi` step only adds to what the connection's view
//! records of its packets and keys (`key_moved`), so what the invariant says of that record (`qs_inv`: `v_keys_ordered`,
//! `held_ok`, `link_ok`) is said of the whole life. `lemma_key_step` is the step the shell's run composes.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_order::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::largest3;
use quic::conn::{conn_cids_by, crypto_carried, crypto_step, log_grown, log_pns, packets_pns, pns_ok};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::pipeline::rx_keys;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// The key phase of a later view: the packets opened and those sealed, each with the number of its keys, only grow, and so
/// does the number of the keys in use.
pub open spec fn kp_grown(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>) -> bool {
    a matches Some(x) ==> b matches Some(y) ==> x.gen <= y.gen && x.rx.is_prefix_of(y.rx) && x.tx.is_prefix_of(y.tx)
}

/// A key phase is there once the 1-RTT keys were installed (`held_ok`), from the first install on: keys forgotten do not
/// come back.
pub open spec fn kp_later(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>) -> bool {
    &&& log_ext(la, lb)
    &&& kp_grown(a, b)
    &&& a is None && b is Some ==> !installed(la, Level::OneRtt) && installed(lb, Level::OneRtt)
}

/// What a step keeps of the connection's record: the log of packets taken, TLS's calls and keys (`TlsCall`), the datagrams
/// sent, and the key phase's packets only grow; a key phase starts at the one install of the connection's life.
pub open spec fn key_moved(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& log_ext(a.log, b.log)
    &&& log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log())
    &&& kp_grown(a.kp, b.kp)
    &&& a.kp is None && b.kp is Some ==> !installed(a.log, Level::OneRtt)
}

/// The key phase held started at an install.
pub open spec fn kp_installed(v: SpecQuicServer) -> bool {
    v.kp is Some ==> installed(v.log, Level::OneRtt)
}

/// `key_moved` between views whose key phases were installed: what `accept` starts (`lemma_accept_installed`) and every
/// step carries (`lemma_key_step`).
pub open spec fn key_carried(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    kp_installed(a) ==> key_moved(a, b) && kp_installed(b)
}

/// `key_carried`, from the key phase and the logs.
proof fn lemma_carried(a: SpecQuicServer, b: SpecQuicServer)
    requires
        kp_later(a.kp, a.log, b.kp, b.log),
        log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log()),
    ensures
        key_carried(a, b),
{
    if installed(a.log, Level::OneRtt) {
        lemma_ext_installed(a.log, b.log, Level::OneRtt);
    }
}

proof fn lemma_later_trans(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>,
    c: Option<SpecKeyPhase>, lc: Seq<TlsCall>)
    requires
        a is Some ==> installed(la, Level::OneRtt),
        kp_later(a, la, b, lb),
        kp_later(b, lb, c, lc),
    ensures
        kp_later(a, la, c, lc),
{
    lemma_ext_trans(la, lb, lc);
    if installed(la, Level::OneRtt) {
        lemma_ext_installed(la, lb, Level::OneRtt);
    }
    if installed(lb, Level::OneRtt) {
        lemma_ext_installed(lb, lc, Level::OneRtt);
    }
    if let (Some(x), Some(y), Some(z)) = (a, b, c) {
        lemma_prefix_trans(x.rx, y.rx, z.rx);
        lemma_prefix_trans(x.tx, y.tx, z.tx);
    }
}

proof fn lemma_prefix_trans(a: Seq<(u64, nat)>, b: Seq<(u64, nat)>, c: Seq<(u64, nat)>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert(a =~= c.subrange(0, a.len() as int)) by {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
            assert(a[i] == b[i]);
            assert(b[i] == c[i]);
        }
    }
}

/// `kp_later` after a longer log.
proof fn lemma_later_ext(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, l: Seq<TlsCall>, lb: Seq<TlsCall>)
    requires
        kp_later(a, la, b, l),
        log_ext(l, lb),
    ensures
        kp_later(a, la, b, lb),
{
    lemma_ext_trans(la, l, lb);
    if installed(l, Level::OneRtt) {
        lemma_ext_installed(l, lb, Level::OneRtt);
    }
}

/// A step that opens and seals nothing.
proof fn lemma_glue_later(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        kp_later(a.kp, a.log, b.kp, b.log),
{
    if a.kp is None && b.kp is Some {
        reveal(one_rtt_from);
        reveal(installed);
    }
}

/// The datagram's packets opened.
pub proof fn lemma_open_later(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair,
    d: Seq<u8>, now: u64, l: Seq<TlsCall>)
    ensures
        kp_later(kp, l, rx_of_kp(c, keys, kp, f, nn, d, now).1, l),
{
    lemma_ext_refl(l);
    crate::qsg::kp::lemma_rx_moved(d, rx_keys(keys, quic::api_spec::pipe_step::opens_1rtt(c)), kp, f, largest3(c), nn, now, c.v_pto_spec());
}

/// After what came before, a step that opens and seals nothing.
proof fn lemma_glue_next(kp: Option<SpecKeyPhase>, l: Seq<TlsCall>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        kp is Some ==> installed(l, Level::OneRtt),
        kp_later(kp, l, a.kp, a.log),
        qs_kp_glue(a, b),
    ensures
        kp_later(kp, l, b.kp, b.log),
{
    lemma_glue_later(a, b);
    lemma_later_trans(kp, l, a.kp, a.log, b.kp, b.log);
}

/// From TLS's step on (`s2`): the refeed of `d` when it completed (`refed`), AEAD_LIMIT_REACHED's close, `settle`.
pub open spec fn tail_mid(refed: bool, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& if refed {
        &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rr, s2b.h3s, s2b.kp,
            s2b.failed_lh)
        &&& log_ext(s2.log, s2b.log)
        &&& qs_kp_glue(s2b, s3)
    } else {
        s3.kp == s2.kp && s3.log == s2.log
    }
    &&& s3c.kp == s3.kp && s3c.log == s3.log
    &&& qs_kp_glue(s3c, new)
}

/// The refeed's packet opened.
#[verifier::spinoff_prover]
pub proof fn lemma_refeed_later(s2: SpecQuicServer, s2b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rr, s2b.h3s, s2b.kp, s2b.failed_lh),
    ensures
        kp_later(s2.kp, s2.log, s2b.kp, s2.log),
{
    hide(rx_of_kp);
    hide(kp_later);
    reveal(h3s_step_refeed_kp);
    let ks = seq![None, None, s2.keys[2]];
    lemma_open_later(s2.h3s.conn, ks, s2.kp, s2.failed_lh, qs_nn(s2), d, now, s2.log);
    lemma_later_refl(s2.kp, s2.log);
}

proof fn lemma_later_refl(a: Option<SpecKeyPhase>, l: Seq<TlsCall>)
    ensures
        kp_later(a, l, a, l),
{
    lemma_ext_refl(l);
}

#[verifier::spinoff_prover]
proof fn lemma_tail_later(kp: Option<SpecKeyPhase>, l: Seq<TlsCall>, refed: bool, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer)
    requires
        kp is Some ==> installed(l, Level::OneRtt),
        kp_later(kp, l, s2.kp, s2.log),
        tail_mid(refed, d, path, now, rr, s2, s2b, s3, s3c, new),
    ensures
        kp_later(kp, l, new.kp, new.log),
{
    hide(kp_later);
    hide(qs_kp_glue);
    assert(kp_later(kp, l, s3c.kp, s3c.log)) by {
        lemma_tail_refeed(kp, l, refed, d, path, now, rr, s2, s2b, s3, s3c, new);
    }
    lemma_glue_next(kp, l, s3c, new);
}

#[verifier::spinoff_prover]
proof fn lemma_tail_refeed(kp: Option<SpecKeyPhase>, l: Seq<TlsCall>, refed: bool, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer)
    requires
        kp is Some ==> installed(l, Level::OneRtt),
        kp_later(kp, l, s2.kp, s2.log),
        tail_mid(refed, d, path, now, rr, s2, s2b, s3, s3c, new),
    ensures
        kp_later(kp, l, s3c.kp, s3c.log),
{
    hide(kp_later);
    hide(qs_kp_glue);
    if refed {
        lemma_refeed_later(s2, s2b, d, path, now, rr);
        lemma_later_ext(s2.kp, s2.log, s2b.kp, s2.log, s2b.log);
        lemma_later_trans(kp, l, s2.kp, s2.log, s2b.kp, s2b.log);
        lemma_glue_next(kp, l, s2b, s3);
    }
}

/// The open's and TLS's halves of `receive_mid_kp`.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_front(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        kp_later(old.kp, old.log, s1.kp, old.log),
        log_ext(old.log, s1.log),
        qs_kp_glue(s1, s2),
{
    crate::qsg::logrx::lemma_rx_ext(old, s1, d);
    assert(h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh));
    crate::qsg::kp::lemma_received_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    lemma_moved_later(old.kp, s1.kp, qs_nn(old), old.log);
}

/// A key phase that moved at most one phase has grown.
proof fn lemma_moved_later(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, nn: SpecKeyPair, l: Seq<TlsCall>)
    requires
        crate::qsg::kp::kp_moved(a, b, nn),
    ensures
        kp_later(a, l, b, l),
{
    lemma_ext_refl(l);
}

/// The refeed's and `settle`'s.
pub proof fn lemma_receive_back(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        tail_mid(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt), d, path, now,
            r.refeed, s2, s2b, s3, s3c, new),
{
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        crate::qsg::logrx::lemma_rx_ext(s2, s2b, d);
    }
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
}

/// What `receive_step` says of the key phase.
proof fn lemma_receive_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (s: (SpecQuicServer, SpecQuicServer, bool, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        kp_later(old.kp, old.log, s.0.kp, old.log),
        log_ext(old.log, s.0.log),
        qs_kp_glue(s.0, s.1),
        tail_mid(s.2, d, path, now, r.refeed, s.1, s.3, s.4, s.5, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_front(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_back(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    (s1, s2, refed, s2b, s3, s3c)
}

/// `pump_mid_kp`'s refeed and `settle`.
pub proof fn lemma_pump_tail(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
    ensures
        qs_kp_glue(old, s2),
        tail_mid(pump_refeeds(old, s2), old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s2, s2b, s3, s3c, new),
{
    if pump_refeeds(old, s2) {
        crate::qsg::logrx::lemma_rx_ext(s2, s2b, old.stash->Some_0.0);
        crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    }
}

/// What `pump_step` says of the key phase.
proof fn lemma_pump_mids(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    p: (nat, nat, nat)) -> (s: (SpecQuicServer, bool, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        qs_kp_glue(old, s.0),
        tail_mid(s.1, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s.0, s.2, s.3, s.4, new),
        conn_cids_by(old.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
        new.tls.tp == old.tls.tp,
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_pump_tail(old, now, r, new, s2, s2b, s3, s3c);
    (s2, pump_refeeds(old, s2), s2b, s3, s3c)
}

/// `receive`: the pipeline, TLS's step, the refeed, `settle`.
proof fn lemma_receive_carried(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        key_carried(old, new),
{
    if kp_installed(old) {
        crate::cids::lemma_issues_receive(old, d, path, now, r, new, ev);
        let (s1, s2, refed, s2b, s3, s3c) = lemma_receive_mid(old, d, path, now, r, new, ev);
        lemma_later_ext(old.kp, old.log, s1.kp, old.log, s1.log);
        lemma_glue_next(old.kp, old.log, s1, s2);
        lemma_tail_later(old.kp, old.log, refed, d, path, now, r.refeed, s2, s2b, s3, s3c, new);
        lemma_carried(old, new);
    }
}

/// `pump_backlog`: only the stash's refeed opens packets.
proof fn lemma_pump_carried(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        key_carried(old, new),
{
    if kp_installed(old) {
        let (s2, refed, s2b, s3, s3c) = lemma_pump_mids(old, now, r, new, ev, p);
        crate::cids::lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
        lemma_ext_refl(old.log);
        lemma_glue_next(old.kp, old.log, old, s2);
        lemma_tail_later(old.kp, old.log, refed, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s2, s2b, s3, s3c, new);
        lemma_carried(old, new);
    }
}

/// `on_timeout`: the previous receive keys may go (§6.5).
proof fn lemma_timeout_carried(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        key_carried(old, new),
{
    crate::cids::lemma_issues_timeout(old, now, rand, new, ev);
    reveal(timeout_step);
    lemma_ext_refl(old.log);
}

/// Our key update rotates; no packet moves.
proof fn lemma_initiate_grown(old: SpecQuicServer, now: u64)
    ensures
        kp_grown(old.kp, qs_initiate(old, now).kp),
        qs_initiate(old, now).h3s == old.h3s,
        qs_initiate(old, now).log == old.log,
        (qs_initiate(old, now).kp is Some) == (old.kp is Some),
        kp_grown(old.kp, old.kp),
{
}

/// The seals add packets under the keys in use.
proof fn lemma_sealed_grown(d: SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>)
    ensures
        kp_grown(kp, rfc_protect_datagram_kp(d, keys, kp).1),
        kp is None ==> rfc_protect_datagram_kp(d, keys, kp).1 is None,
{
    if let Some(k) = kp {
        lemma_keyed_grown(d.packets, keys, k);
    }
}

proof fn lemma_keyed_grown(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    ensures
        kp_grown(Some(k), Some(protect_keyed_kp(ps, keys, k).1)),
    decreases ps.len(),
{
    hide(kp_grown);
    if ps.len() == 0 {
        lemma_grown_refl(k);
    }
    if ps.len() > 0 {
        lemma_keyed_grown(ps.drop_last(), keys, k);
        let m = protect_keyed_kp(ps.drop_last(), keys, k).1;
        lemma_seal_grown(m, ps.last());
        lemma_grown_via(Some(k), Some(m), Some(kp_tx_next(m, ps.last())));
    }
}

proof fn lemma_grown_refl(k: SpecKeyPhase)
    ensures
        kp_grown(Some(k), Some(k)),
{
}

/// One packet sealed.
proof fn lemma_seal_grown(m: SpecKeyPhase, p: SpecOutPacket)
    ensures
        kp_grown(Some(m), Some(kp_tx_next(m, p))),
{
    assert(m.tx.is_prefix_of(kp_tx_next(m, p).tx));
}

/// `transmit`'s seals.
#[verifier::spinoff_prover]
proof fn lemma_tx_grown(m: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, p, o),
    ensures
        kp_grown(m.kp, new.kp),
        m.kp is None ==> new.kp is None,
        new.log == m.log,
{
    hide(rfc_protect_datagram_kp);
    hide(kp_grown);
    reveal(qs_tx_kp);
    let l = new.v_conn_spec().v_out_log().last();
    lemma_sealed_grown(l, m.keys, m.kp);
    let x = if p is Some { rfc_protect_datagram_kp(l, m.keys, m.kp).1 } else { m.kp };
    lemma_grown_cut(m.kp, x, new.kp);
}

/// Forgetting the keys, or keeping what was there.
proof fn lemma_grown_cut(a: Option<SpecKeyPhase>, x: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>)
    requires
        a == x || kp_grown(a, x),
        b is None || b == x,
    ensures
        kp_grown(a, b),
{
}

/// `transmit`'s two steps.
proof fn lemma_tx_mid(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>) -> (m: SpecQuicServer)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        m.kp == qs_updated(old, now, p is Some).kp,
        m.log == qs_updated(old, now, p is Some).log,
        qs_tx_kp(m, now, new, p, o),
{
    hide(qs_initiate);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    m
}

/// The key phase and the TLS log over `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_kept(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        kp_grown(old.kp, new.kp),
        old.kp is None ==> new.kp is None,
        new.log == old.log,
{
    hide(qs_initiate);
    hide(kp_grown);
    let m = lemma_tx_mid(old, now, new, p, o);
    lemma_initiate_grown(old, now);
    lemma_tx_grown(m, now, new, p, o);
    lemma_grown_via(old.kp, m.kp, new.kp);
}

/// `transmit` calls no TLS and takes no packet.
pub proof fn lemma_tx_log(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        new.log == old.log,
        new.tls == old.tls,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(qs_tx_kp);
}

/// `transmit`: our key update when due, then the datagram's seals.
proof fn lemma_transmit_carried(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        key_carried(old, new),
{
    hide(kp_grown);
    crate::cids::lemma_issues_transmit(old, now, new, p, o);
    lemma_tx_kept(old, now, new, p, o);
    lemma_ext_refl(old.log);
}

proof fn lemma_grown_via(a: Option<SpecKeyPhase>, m: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>)
    requires
        kp_grown(a, m),
        kp_grown(m, b),
        m is None ==> b is None,
    ensures
        kp_grown(a, b),
{
    if let (Some(p), Some(q), Some(r)) = (a, m, b) {
        lemma_prefix_trans(p.rx, q.rx, r.rx);
        lemma_prefix_trans(p.tx, q.tx, r.tx);
    }
}

proof fn lemma_reset_carried(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        key_carried(old, new),
{
    crate::cids::lemma_issues_reset(old, d, now, new, ev);
    reveal(qs_reset_step);
    lemma_kept_carried(old, new);
}

proof fn lemma_respond_carried(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer,
    e: Seq<AppEvent>, x: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, e, x),
    ensures
        key_carried(old, new),
{
    crate::cids::lemma_issues_respond(old, id, resp, fin, new, e, x);
    reveal(respond_step);
    lemma_kept_carried(old, new);
}

proof fn lemma_body_carried(old: SpecQuicServer, id: u64, data: Seq<u8>, fin: bool, new: SpecQuicServer, e: Seq<AppEvent>,
    x: Result<usize, SendError>)
    requires
        send_body_step(old, id, data, fin, new, e, x),
    ensures
        key_carried(old, new),
{
    crate::cids::lemma_issues_body(old, id, data, fin, new, e, x);
    reveal(send_body_step);
    lemma_kept_carried(old, new);
}

/// `accept`: no 1-RTT key before TLS's first step.
proof fn lemma_accept_glues(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (s: (SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        s.0.kp is None,
        qs_kp_glue(s.0, s.1),
        qs_kp_glue(s.1, new),
{
    hide(qs_kp_glue);
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    (s1, s2)
}

/// An accepted connection's 1-RTT keys, if it has any yet, were installed.
pub proof fn lemma_accept_installed(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        kp_installed(new),
{
    let (s1, s2) = lemma_accept_glues(d, path, now, r, tp, new, ev);
    lemma_glue_later(s1, s2);
    lemma_glue_next(s1.kp, s1.log, s2, new);
}

/// Every `QuicServerApi` step only adds to the connection's record (RFC 9001 §5.5, §6.1, §6.4 over its life).
pub proof fn lemma_key_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> key_carried(old, new),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> key_carried(old, new),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> key_carried(old, new),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_reset_step(old, d, now, new, ev) ==> key_carried(old, new),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> key_carried(old, new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> key_carried(old, new),
        qs_retire_step(old, new) ==> key_carried(old, new),
        crate::api::qs_count_step(old, new) ==> key_carried(old, new),
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> key_carried(old, new),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> key_carried(old, new),
        crate::api::qs_count_step(old, new) ==> key_carried(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> key_carried(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> key_carried(old, new),
{
    hide(key_carried);
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        lemma_kept_carried(old, new);
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies key_carried(old, new) by {
        lemma_receive_carried(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies key_carried(old, new) by {
        lemma_timeout_carried(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies key_carried(old, new) by {
        lemma_pump_carried(old, now, r, new, ev, p);
    }
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, o) implies key_carried(old, new) by {
        lemma_transmit_carried(old, now, new, p, o);
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
        qs_reset_step(old, d, now, new, ev) implies key_carried(old, new) by {
        lemma_reset_carried(old, d, now, new, ev);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies key_carried(old, new) by {
        lemma_kept_carried(old, new);
    }
    if qs_retire_step(old, new) {
        crate::cids::lemma_issues_retire(old, new);
        lemma_kept_carried(old, new);
    }
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        lemma_kept_carried(old, new);
    }
    assert forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) implies key_carried(old, new) by {
        lemma_goaway_carried(old, new, ev);
    }
    assert forall|now: u64| #[trigger] qs_end_step(old, new, now) implies key_carried(old, new) by {
        lemma_end_carried(old, new, now);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies key_carried(old, new) by {
        lemma_respond_carried(old, id, resp, fin, new, e, x);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies key_carried(old, new) by {
        lemma_body_carried(old, id, data, fin, new, e, x);
    }
    if crate::api::qs_count_step(old, new) {
        lemma_kept_carried(old, new);
    }
}

proof fn lemma_goaway_carried(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_goaway_step(old, new, ev),
    ensures
        key_carried(old, new),
{
    crate::cids::lemma_issues_goaway(old, new, ev);
    lemma_kept_carried(old, new);
}

proof fn lemma_end_carried(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        key_carried(old, new),
{
    crate::cids::lemma_issues_end(old, new, now);
    lemma_kept_carried(old, new);
}

/// The key phase kept, or forgotten with the 1-RTT keys (`qs_h3s_only`).
proof fn lemma_kept_carried(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_h3s_only(a, b),
        log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log()),
    ensures
        key_carried(a, b),
{
    lemma_ext_refl(a.log);
}

} // verus!

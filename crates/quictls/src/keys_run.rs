//! RFC 9001 §5.5, §6.1, §6.4 over a connection's life: every `QuicServerApi` step carries the key phase's history
//! (`KpHist`, quic's api_spec/p4d_order.rs) to one some opens, seals and updates later. `lemma_key_step` is the step the
//! shell's run composes (`keys_ok`); the history itself is existential, nothing computes it.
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

/// Every packet number the history protected is a 1-RTT packet's of the log.
#[verifier::opaque]
pub open spec fn tx_logged(h: KpHist, log: Seq<SpecOutDatagram>) -> bool {
    forall|a: (u64, int)| #[trigger] h.tx.contains(a) ==> log_pns(log, PacketKind::OneRtt).contains(a.0)
}

/// `h` is a history of `v`'s key phase, once it is installed: it starts at TLS's 1-RTT secrets. And every CRYPTO frame sent
/// so far carries its own level's bytes (`crypto_carried`), so retransmitted data keeps its keys (RFC 9001 §4, §4.9).
pub open spec fn key_hist_ok(v: SpecQuicServer, h: KpHist) -> bool {
    &&& v.kp is Some ==> kp_hist_of(v.kp, h) && kp_installed(v.log, h) && tx_logged(h, v.v_conn_spec().v_out_log())
    &&& crypto_carried(v.v_conn_spec())
}

/// `n` starts at the install of the 1-RTT keys `log` names, of which there is one (`held_ok`): phase 0 under the keys of
/// TLS's 1-RTT secrets, the next phase from those secrets one "quic ku" on.
#[verifier::opaque]
pub open spec fn kp_installed(log: Seq<TlsCall>, n: KpHist) -> bool {
    exists|cur: SpecKeyPair, sec: (Seq<u8>, Seq<u8>)| #[trigger] one_rtt_from(log, cur, sec) && kp_reach(
        kp_hist_init(cur, keys_of_sec(sec, cur)),
        n,
    )
}

/// `n` is `b`'s history after a step from `a`, whose history is `h`: `h` some events later, or, where the step installed the
/// keys, one that starts there. Keys forgotten do not come back: the install is the connection's first.
pub open spec fn key_moved(a: SpecQuicServer, h: KpHist, b: SpecQuicServer, n: KpHist) -> bool {
    &&& key_hist_ok(b, n)
    &&& log_ext(a.log, b.log)
    &&& b.kp is Some ==> (a.kp is Some && kp_reach(h, n)) || (a.kp is None && !installed(a.log, Level::OneRtt))
}

/// The key phase of an accepted connection has a history that starts at an install, with nothing sealed.
pub open spec fn key_started(b: SpecQuicServer) -> bool {
    exists|n: KpHist| #[trigger] key_hist_ok(b, n)
}

/// The step carries any history of `a`'s to one of `b`'s.
pub open spec fn key_carried(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    forall|h: KpHist| #[trigger] key_hist_ok(a, h) ==> exists|n: KpHist| #[trigger] key_moved(a, h, b, n)
}

proof fn lemma_log_pns_grown(a: Seq<SpecOutDatagram>, b: Seq<SpecOutDatagram>, k: PacketKind)
    requires
        log_grown(a, b),
    ensures
        forall|x: u64| #[trigger] log_pns(a, k).contains(x) ==> log_pns(b, k).contains(x),
    decreases b.len(),
{
    if a.len() < b.len() {
        let b0 = b.drop_last();
        assert(log_grown(a, b0)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] b0[i] == a[i] by {
                assert(b[i] == a[i]);
            }
        }
        lemma_log_pns_grown(a, b0, k);
        let (p, q) = (log_pns(b0, k), packets_pns(b.last().packets, k));
        assert forall|x: u64| #[trigger] p.contains(x) implies log_pns(b, k).contains(x) by {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == x;
            assert((p + q)[i] == x);
        }
    } else {
        assert(a =~= b);
    }
}

/// A longer log, and no more packets protected: `tx_logged` stays.
proof fn lemma_logged_kept(h: KpHist, a: Seq<SpecOutDatagram>, n: KpHist, b: Seq<SpecOutDatagram>)
    requires
        tx_logged(h, a),
        log_grown(a, b),
        n.tx.subset_of(h.tx),
    ensures
        tx_logged(n, b),
{
    reveal(tx_logged);
    lemma_log_pns_grown(a, b, PacketKind::OneRtt);
    assert forall|t: (u64, int)| #[trigger] n.tx.contains(t) implies log_pns(b, PacketKind::OneRtt).contains(t.0) by {
        assert(h.tx.contains(t));
    }
}

/// `n` is a history of `b` after steps from `a`, whose history is `h`, that open packets and seal none; `la` and `lb` are the
/// TLS logs.
spec fn rx_moved(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, h: KpHist, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, n: KpHist)
    -> bool {
    &&& log_ext(la, lb)
    &&& b is Some ==> {
        &&& kp_hist_of(b, n)
        &&& n.tx.subset_of(h.tx)
        &&& (a is Some && kp_reach(h, n)) || (a is None && !installed(la, Level::OneRtt) && kp_installed(lb, n))
    }
}

/// The install stays the log's, and so does the start of the history some events later.
proof fn lemma_installed_reach(la: Seq<TlsCall>, m: KpHist, lb: Seq<TlsCall>, n: KpHist)
    requires
        kp_installed(la, m),
        log_ext(la, lb),
        kp_reach(m, n),
    ensures
        kp_installed(lb, n),
{
    reveal(kp_installed);
    let (cur, sec) = choose|cur: SpecKeyPair, sec: (Seq<u8>, Seq<u8>)| #[trigger] one_rtt_from(la, cur, sec) && kp_reach(
        kp_hist_init(cur, keys_of_sec(sec, cur)),
        m,
    );
    lemma_ext_from(la, lb, cur, sec);
    lemma_kp_init(cur, keys_of_sec(sec, cur));
    lemma_kp_reach_trans(kp_hist_init(cur, keys_of_sec(sec, cur)), m, n);
}

/// A history that starts at the log's install: the log has one.
proof fn lemma_installed_logged(l: Seq<TlsCall>, n: KpHist)
    requires
        kp_installed(l, n),
    ensures
        installed(l, Level::OneRtt),
{
    reveal(kp_installed);
    reveal(one_rtt_from);
    reveal(installed);
}

/// Composes: `h` to `m` to `n`.
proof fn lemma_rx_trans(
    a: Option<SpecKeyPhase>,
    la: Seq<TlsCall>,
    h: KpHist,
    b: Option<SpecKeyPhase>,
    lb: Seq<TlsCall>,
    m: KpHist,
    c: Option<SpecKeyPhase>,
    lc: Seq<TlsCall>,
    n: KpHist,
)
    requires
        kp_hist_of(a, h),
        a is Some ==> installed(la, Level::OneRtt),
        rx_moved(a, la, h, b, lb, m),
        rx_moved(b, lb, m, c, lc, n),
        n.tx.subset_of(m.tx),
        m.tx.subset_of(h.tx),
    ensures
        rx_moved(a, la, h, c, lc, n),
{
    lemma_ext_trans(la, lb, lc);
    if installed(la, Level::OneRtt) {
        lemma_ext_installed(la, lb, Level::OneRtt);
    }
    if c is Some && b is Some {
        if a is Some {
            lemma_kp_reach_trans(h, m, n);
        } else {
            lemma_installed_reach(lb, m, lc, n);
        }
    }
}

/// The history at the install.
proof fn lemma_install_start(l: Seq<TlsCall>, cur: SpecKeyPair, sec: (Seq<u8>, Seq<u8>)) -> (n: KpHist)
    requires
        one_rtt_from(l, cur, sec),
    ensures
        n == kp_hist_init(cur, keys_of_sec(sec, cur)),
        kp_hist_ok(n),
        kp_installed(l, n),
{
    reveal(kp_installed);
    let n = kp_hist_init(cur, keys_of_sec(sec, cur));
    lemma_kp_init(cur, keys_of_sec(sec, cur));
    lemma_kp_reach_refl(n);
    n
}

/// A step that opens and seals nothing (`qs_kp_glue`).
proof fn lemma_glue_moved(a: SpecQuicServer, b: SpecQuicServer, h: KpHist) -> (n: KpHist)
    requires
        kp_hist_of(a.kp, h),
        qs_kp_glue(a, b),
    ensures
        rx_moved(a.kp, a.log, h, b.kp, b.log, n),
        n.tx.subset_of(h.tx),
{
    if a.kp is None && b.kp is Some {
        lemma_install_start(b.log, b.keys[2]->Some_0, b.sec->Some_0)
    } else {
        lemma_kp_reach_refl(h);
        h
    }
}

/// A datagram opened: each 1-RTT packet of it one event.
proof fn lemma_open_moved(
    c: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    now: u64,
    l: Seq<TlsCall>,
    h: KpHist,
) -> (n: KpHist)
    requires
        kp_hist_of(kp, h),
    ensures
        rx_moved(kp, l, h, rx_of_kp(c, keys, kp, f, nn, d, now).1, l, n),
        n.tx.subset_of(h.tx),
{
    hide(rfc_open_datagram_kp);
    lemma_ext_refl(l);
    let k = rx_keys(keys, c.v_live(PacketKind::OneRtt));
    if kp is Some {
        lemma_rx_reach(d, k, kp, f, largest3(c), nn, now, c.v_pto_spec(), h)
    } else {
        crate::qsg::kp::lemma_rx_moved(d, k, kp, f, largest3(c), nn, now, c.v_pto_spec());
        h
    }
}

/// The refeed of a datagram.
proof fn lemma_refeed_moved(
    o: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    s: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
    l: Seq<TlsCall>,
    h: KpHist,
) -> (n: KpHist)
    requires
        kp_hist_of(kp, h),
        h3s_step_refeed_kp(o, keys, kp, f, nn, d, path, now, rand, s, kp1, f1),
    ensures
        rx_moved(kp, l, h, kp1, l, n),
        n.tx.subset_of(h.tx),
{
    hide(rx_of_kp);
    reveal(h3s_step_refeed_kp);
    lemma_kp_reach_refl(h);
    lemma_ext_refl(l);
    if kp1 == kp {
        h
    } else {
        lemma_open_moved(o.conn, seq![None, None, keys[2]], kp, f, nn, d, now, l, h)
    }
}

/// A step that only opens, over the whole log: its history is `a`'s some opens and updates later.
proof fn lemma_moved_of(a: SpecQuicServer, h: KpHist, b: SpecQuicServer, n: KpHist)
    requires
        key_hist_ok(a, h),
        a.kp is Some || h.tx == Set::<(u64, int)>::empty(),
        rx_moved(a.kp, a.log, h, b.kp, b.log, n),
        n.tx.subset_of(h.tx),
        log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log()),
        crypto_step(a.v_conn_spec(), b.v_conn_spec()),
    ensures
        key_moved(a, h, b, n),
{
    if b.kp is Some {
        if a.kp is None {
            reveal(tx_logged);
        }
        lemma_logged_kept(h, a.v_conn_spec().v_out_log(), n, b.v_conn_spec().v_out_log());
    }
    if a.kp is Some && b.kp is Some {
        lemma_installed_reach(a.log, h, b.log, n);
    }
}

/// The packets' entries after the steps: the log longer.
proof fn lemma_rx_longer(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, h: KpHist, b: Option<SpecKeyPhase>, l: Seq<TlsCall>, n: KpHist,
    lb: Seq<TlsCall>)
    requires
        rx_moved(a, la, h, b, l, n),
        log_ext(l, lb),
    ensures
        rx_moved(a, la, h, b, lb, n),
{
    lemma_ext_trans(la, l, lb);
    if b is Some && kp_installed(l, n) {
        lemma_kp_reach_refl(n);
        lemma_installed_reach(l, n, lb, n);
    }
}

/// `h`, or an empty one while no 1-RTT key is installed.
spec fn start_of(a: SpecQuicServer, h: KpHist) -> KpHist {
    if a.kp is Some {
        h
    } else {
        KpHist { tx: Set::empty(), ..h }
    }
}

/// From TLS's step on (`s2`): the refeed of `d` when it completed (`refed`), AEAD_LIMIT_REACHED's close, `settle`.
spec fn tail_mid(refed: bool, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>, s2: SpecQuicServer, s2b: SpecQuicServer,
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

/// `rx_moved`, no packet number added.
spec fn rx_kept(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, h: KpHist, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, n: KpHist)
    -> bool {
    rx_moved(a, la, h, b, lb, n) && n.tx.subset_of(h.tx) && kp_hist_of(b, n)
}

/// `glue` after what `h` came to.
proof fn lemma_glue_next(kp: Option<SpecKeyPhase>, l: Seq<TlsCall>, h: KpHist, a: SpecQuicServer, m: KpHist, b: SpecQuicServer)
    -> (n: KpHist)
    requires
        kp_hist_of(kp, h),
        kp is Some ==> installed(l, Level::OneRtt),
        rx_kept(kp, l, h, a.kp, a.log, m),
        qs_kp_glue(a, b),
    ensures
        rx_kept(kp, l, h, b.kp, b.log, n),
{
    let n = lemma_glue_moved(a, b, m);
    lemma_rx_trans(kp, l, h, a.kp, a.log, m, b.kp, b.log, n);
    n
}

proof fn lemma_tail_moved(kp: Option<SpecKeyPhase>, l: Seq<TlsCall>, h: KpHist, h2: KpHist, refed: bool, d: Seq<u8>,
    path: PathId, now: u64, rr: Seq<u8>, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer,
    new: SpecQuicServer) -> (n: KpHist)
    requires
        kp_hist_of(kp, h),
        kp is Some ==> installed(l, Level::OneRtt),
        rx_kept(kp, l, h, s2.kp, s2.log, h2),
        tail_mid(refed, d, path, now, rr, s2, s2b, s3, s3c, new),
    ensures
        rx_kept(kp, l, h, new.kp, new.log, n),
{
    let h3 = if refed {
        let hb = lemma_refeed_moved(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rr, s2b.h3s, s2b.kp,
            s2b.failed_lh, s2.log, h2);
        lemma_rx_longer(s2.kp, s2.log, h2, s2b.kp, s2.log, hb, s2b.log);
        lemma_rx_trans(kp, l, h, s2.kp, s2.log, h2, s2b.kp, s2b.log, hb);
        lemma_glue_next(kp, l, h, s2b, hb, s3)
    } else {
        h2
    };
    lemma_glue_next(kp, l, h, s3c, h3, new)
}

/// The open's and TLS's halves of `receive_mid_kp`.
proof fn lemma_receive_front(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        s1.kp == rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).1,
        log_ext(old.log, s1.log),
        qs_kp_glue(s1, s2),
{
    crate::qsg::logrx::lemma_rx_ext(old, s1, d);
    reveal(h3s_step_receive_kp);
}

/// The refeed's and `settle`'s.
proof fn lemma_receive_back(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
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
        s.0.kp == rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).1,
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

/// `receive`: the pipeline, TLS's step, the refeed, `settle`.
proof fn lemma_receive_moved(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, h: KpHist) -> (n: KpHist)
    requires
        receive_step(old, d, path, now, r, new, ev),
        key_hist_ok(old, h),
    ensures
        key_moved(old, h, new, n),
{
    crate::cids::lemma_issues_receive(old, d, path, now, r, new, ev);
    let (s1, s2, refed, s2b, s3, s3c) = lemma_receive_mid(old, d, path, now, r, new, ev);
    let h0 = start_of(old, h);
    if old.kp is Some {
        lemma_installed_logged(old.log, h);
    }
    let h1 = lemma_open_moved(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now, old.log, h0);
    lemma_rx_longer(old.kp, old.log, h0, s1.kp, old.log, h1, s1.log);
    let h2 = lemma_glue_next(old.kp, old.log, h0, s1, h1, s2);
    let n = lemma_tail_moved(old.kp, old.log, h0, h2, refed, d, path, now, r.refeed, s2, s2b, s3, s3c, new);
    lemma_moved_of(old, h0, new, n);
    n
}

/// What `accepted_ok` says of the key phase.
#[verifier::spinoff_prover]
proof fn lemma_accept_glues(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (s: (SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        s.0.kp is None,
        qs_kp_glue(s.0, s.1),
        qs_kp_glue(s.1, new),
        !installed(s.0.log, Level::OneRtt),
{
    hide(qs_kp_glue);
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    reveal(installed);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    assert forall|i: int| 0 <= i < s1.log.len() implies !(#[trigger] s1.log[i] is Installed) by {
        assert(!crate::api_spec::qs_acts::is_tls(s1.log[i]));
    }
    (s1, s2)
}

/// `accept`: no 1-RTT packet opened or sealed yet; TLS's step may have installed the 1-RTT keys.
proof fn lemma_accept_started(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        key_started(new),
{
    let (s1, s2) = lemma_accept_glues(d, path, now, r, tp, new, ev);
    let h0 = kp_hist_init(arbitrary(), arbitrary());
    lemma_ext_refl(s1.log);
    let h1 = lemma_glue_next(s1.kp, s1.log, h0, s1, h0, s2);
    let n = lemma_glue_next(s1.kp, s1.log, h0, s2, h1, new);
    assert(tx_logged(n, new.v_conn_spec().v_out_log())) by {
        reveal(tx_logged);
    }
    crate::cids::lemma_accept_state(d, path, now, r, tp, new, ev);
    assert(key_hist_ok(new, n));
}

/// `pump_mid_kp`'s refeed and `settle`.
proof fn lemma_pump_tail(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer,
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
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_pump_tail(old, now, r, new, s2, s2b, s3, s3c);
    (s2, pump_refeeds(old, s2), s2b, s3, s3c)
}

/// `pump_backlog`: only the stash's refeed opens packets.
proof fn lemma_pump_moved(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    p: (nat, nat, nat), h: KpHist) -> (n: KpHist)
    requires
        pump_step(old, now, r, new, ev, p),
        key_hist_ok(old, h),
    ensures
        key_moved(old, h, new, n),
{
    let (s2, refed, s2b, s3, s3c) = lemma_pump_mids(old, now, r, new, ev, p);
    crate::cids::lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
    let h0 = start_of(old, h);
    if old.kp is Some {
        lemma_installed_logged(old.log, h);
    }
    lemma_kp_reach_refl(h0);
    lemma_ext_refl(old.log);
    let h2 = lemma_glue_next(old.kp, old.log, h0, old, h0, s2);
    let n = lemma_tail_moved(old.kp, old.log, h0, h2, refed, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s2, s2b,
        s3, s3c, new);
    lemma_moved_of(old, h0, new, n);
    n
}

/// `on_timeout`: the previous receive keys may go (§6.5).
proof fn lemma_timeout_moved(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>, h: KpHist)
    -> (n: KpHist)
    requires
        timeout_step(old, now, rand, new, ev),
        key_hist_ok(old, h),
    ensures
        key_moved(old, h, new, n),
{
    crate::cids::lemma_issues_timeout(old, now, rand, new, ev);
    reveal(timeout_step);
    lemma_ext_refl(old.log);
    if old.kp is Some {
        let x = KpAt { e: KpEv::Timeout, nn: h.k.next, now, pto: 0 };
        lemma_kp_reach_refl(h);
        lemma_kp_reach_step(h, h, x);
        let n = kp_hist_next(h, x.e, x.nn, x.now, x.pto);
        lemma_installed_reach(old.log, h, new.log, n);
        lemma_logged_kept(h, old.v_conn_spec().v_out_log(), n, new.v_conn_spec().v_out_log());
        n
    } else {
        h
    }
}

/// The key phase kept, or forgotten with the 1-RTT keys (`qs_h3s_only`).
proof fn lemma_kept_moved(a: SpecQuicServer, h: KpHist, b: SpecQuicServer)
    requires
        key_hist_ok(a, h),
        qs_h3s_only(a, b),
        log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log()),
        crypto_step(a.v_conn_spec(), b.v_conn_spec()),
    ensures
        key_moved(a, h, b, h),
{
    if a.kp is Some {
        lemma_logged_kept(h, a.v_conn_spec().v_out_log(), h, b.v_conn_spec().v_out_log());
    }
    lemma_kp_reach_refl(h);
    lemma_ext_refl(a.log);
}

/// `packets_pns` in order and from `lo` on: so are the packets' own numbers.
proof fn lemma_pns_1rtt(ps: Seq<SpecOutPacket>, lo: u64, hi: u64)
    requires
        pns_ok(packets_pns(ps, PacketKind::OneRtt), hi),
        forall|j: int| 0 <= j < packets_pns(ps, PacketKind::OneRtt).len() ==> lo <= #[trigger] packets_pns(ps, PacketKind::OneRtt)[j],
    ensures
        pns_1rtt_in(ps, lo, hi),
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt ==> packets_pns(ps, PacketKind::OneRtt).contains(ps[i].pn),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let p0 = ps.drop_last();
        let l = ps.len() - 1;
        let s = packets_pns(ps, PacketKind::OneRtt);
        let s0 = packets_pns(p0, PacketKind::OneRtt);
        assert forall|j: int| 0 <= j < s0.len() implies #[trigger] s0[j] == s[j] by {}
        lemma_pns_1rtt(p0, lo, hi);
        if ps[l].kind is OneRtt {
            assert(s[s0.len() as int] == ps[l].pn);
        }
        assert forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt implies s.contains(ps[i].pn) by {
            if i < l {
                assert(p0[i] == ps[i]);
                let j = choose|j: int| 0 <= j < s0.len() && s0[j] == ps[i].pn;
                assert(s[j] == ps[i].pn);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < ps.len() && (#[trigger] ps[i]).kind is OneRtt && (#[trigger] ps[j]).kind
            is OneRtt implies ps[i].pn < ps[j].pn by {
            assert(p0[i] == ps[i]);
            if j < l {
                assert(p0[j] == ps[j]);
            } else {
                let x = choose|x: int| 0 <= x < s0.len() && s0[x] == ps[i].pn;
                assert(s[x] < s[s0.len() as int]);
            }
        }
        assert forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt implies lo <= ps[i].pn < hi by {
            let x = choose|x: int| 0 <= x < s.len() && s[x] == ps[i].pn;
        }
    }
}

/// Our own key update, when due and permitted (`qs_initiate`).
proof fn lemma_initiate_moved(old: SpecQuicServer, now: u64, h: KpHist) -> (n: KpHist)
    requires
        key_hist_ok(old, h),
    ensures
        key_moved(old, h, qs_initiate(old, now), n),
        n.tx == h.tx,
{
    hide(qs_nn);
    lemma_kp_reach_refl(h);
    lemma_ext_refl(old.log);
    if old.kp is Some && ku_due(old.kp->Some_0) && qs_may(old, old.kp->Some_0, now) {
        let e = KpEv::Initiate {
            confirmed: old.h3s.conn.v_live(PacketKind::OneRtt),
            acked: old.h3s.conn.v_sent(PacketKind::OneRtt).largest_acked,
        };
        let x = KpAt { e, nn: qs_nn(old), now, pto: old.h3s.conn.v_pto_spec() };
        lemma_kp_reach_step(h, h, x);
        let n = kp_hist_next(h, x.e, x.nn, x.now, x.pto);
        lemma_installed_reach(old.log, h, old.log, n);
        let l = old.v_conn_spec().v_out_log();
        assert(log_grown(l, l));
        lemma_logged_kept(h, l, n, l);
        n
    } else {
        h
    }
}

/// The seals of one datagram, above every packet number sealed before.
proof fn lemma_seals_moved(l0: Seq<SpecOutDatagram>, d: SpecOutDatagram, hi: u64, keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>, h1: KpHist) -> (n: KpHist)
    requires
        pns_ok(log_pns(l0.push(d), PacketKind::OneRtt), hi),
        kp is Some,
        kp_hist_of(kp, h1),
        tx_logged(h1, l0),
    ensures
        kp_hist_of(rfc_protect_datagram_kp(d, keys, kp).1, n),
        kp_reach(h1, n),
        tx_logged(n, l0.push(d)),
{
    hide(rfc_protect_datagram_kp);
    let l1 = l0.push(d);
    let (a, b) = (log_pns(l0, PacketKind::OneRtt), packets_pns(d.packets, PacketKind::OneRtt));
    assert(l1.drop_last() =~= l0);
    assert(pns_ok(a + b, hi));
    let lo = if b.len() > 0 { b[0] } else { hi };
    assert forall|j: int| 0 <= j < b.len() implies lo <= #[trigger] b[j] && b[j] < hi by {
        assert((a + b)[a.len() + j] == b[j]);
        assert((a + b)[a.len() as int] == b[0]);
    }
    assert(pns_ok(b, hi)) by {
        assert forall|x: int, y: int| 0 <= x < y < b.len() implies #[trigger] b[x] < #[trigger] b[y] by {
            assert((a + b)[a.len() + x] == b[x] && (a + b)[a.len() + y] == b[y]);
        }
    }
    assert(tx_below(h1, lo)) by {
        reveal(tx_logged);
        assert forall|t: (u64, int)| #[trigger] h1.tx.contains(t) implies t.0 < lo by {
            assert(a.contains(t.0));
            let x = choose|x: int| 0 <= x < a.len() && a[x] == t.0;
            assert((a + b)[x] == t.0);
            if b.len() > 0 {
                assert((a + b)[a.len() as int] == b[0]);
            }
        }
    }
    lemma_pns_1rtt(d.packets, lo, hi);
    let n = lemma_tx_reach(d, keys, kp, h1, lo, hi);
    assert(tx_logged(n, l1)) by {
        reveal(tx_logged);
        assert forall|t: (u64, int)| #[trigger] n.tx.contains(t) implies log_pns(l1, PacketKind::OneRtt).contains(t.0) by {
            if h1.tx.contains(t) {
                assert(a.contains(t.0));
                let x = choose|x: int| 0 <= x < a.len() && a[x] == t.0;
                assert((a + b)[x] == t.0);
            } else {
                assert(b.contains(t.0));
                let y = choose|y: int| 0 <= y < b.len() && b[y] == t.0;
                assert((a + b)[a.len() + y] == t.0);
            }
        }
    }
    n
}

/// What `transmit_step` says of the key phase, `i` being the state after our key update.
#[verifier::spinoff_prover]
proof fn lemma_transmit_mid(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>, i: SpecQuicServer)
    -> (m: SpecQuicServer)
    requires
        transmit_step(old, now, new, p, o),
        i == qs_initiate(old, now),
    ensures
        m.kp == i.kp,
        i.log == old.log,
        new.log == old.log,
        ({
            let (l0, l1) = (old.v_conn_spec().v_out_log(), new.v_conn_spec().v_out_log());
            if p is None {
                l1 == l0 && new.kp == kp_synced(new.keys, m.kp)
            } else {
                &&& l1 == l0.push(l1.last())
                &&& new.kp == kp_synced(new.keys, rfc_protect_datagram_kp(l1.last(), m.keys, m.kp).1)
            }
        }),
        pns_ok(log_pns(new.v_conn_spec().v_out_log(), PacketKind::OneRtt),
            new.v_conn_spec().v_sent(PacketKind::OneRtt).next_pn_spec()),
{
    hide(rfc_protect_datagram_kp);
    lemma_initiate_conn(old, now);
    assert(i.log == old.log);
    reveal(transmit_step);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    lemma_close_log(i, m, now);
    reveal(qs_tx_kp);
    reveal(pn_inv);
    m
}

/// The history of a transmit, `h1` being the one after our key update: `m` is where the datagram is protected.
proof fn lemma_sent_moved(l0: Seq<SpecOutDatagram>, l1: Seq<SpecOutDatagram>, sent: bool, hi: u64, m: SpecQuicServer,
    new: SpecQuicServer, h1: KpHist) -> (n: KpHist)
    requires
        pns_ok(log_pns(l1, PacketKind::OneRtt), hi),
        !sent ==> l1 == l0 && new.kp == kp_synced(new.keys, m.kp),
        sent ==> l1 == l0.push(l1.last()) && new.kp == kp_synced(new.keys, rfc_protect_datagram_kp(l1.last(), m.keys, m.kp).1),
        m.kp is Some ==> kp_hist_of(m.kp, h1) && tx_logged(h1, l0),
        m.kp is None ==> !sent || rfc_protect_datagram_kp(l1.last(), m.keys, m.kp).1 is None,
    ensures
        new.kp is Some ==> m.kp is Some && kp_hist_of(new.kp, n) && tx_logged(n, l1),
        n == h1 || kp_reach(h1, n),
{
    hide(rfc_protect_datagram_kp);
    if sent && m.kp is Some {
        lemma_seals_moved(l0, l1.last(), hi, m.keys, m.kp, h1)
    } else {
        h1
    }
}

/// `transmit`: our key update when due, then the datagram's seals, each above every packet number sealed before.
proof fn lemma_transmit_moved(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>, h: KpHist) -> (n: KpHist)
    requires
        transmit_step(old, now, new, p, o),
        key_hist_ok(old, h),
    ensures
        key_moved(old, h, new, n),
{
    let i = qs_initiate(old, now);
    let m = lemma_transmit_mid(old, now, new, p, o, i);
    assert(crypto_step(old.v_conn_spec(), new.v_conn_spec())) by {
        crate::cids::lemma_issues_transmit(old, now, new, p, o);
    }
    let h1 = lemma_initiate_moved(old, now, h);
    lemma_initiate_conn(old, now);
    let (l0, l1) = (old.v_conn_spec().v_out_log(), new.v_conn_spec().v_out_log());
    if m.kp is None && p is Some {
        lemma_no_kp(l1.last(), m.keys);
    }
    let n = lemma_sent_moved(l0, l1, p is Some, new.v_conn_spec().v_sent(PacketKind::OneRtt).next_pn_spec(), m, new, h1);
    if old.kp is Some {
        lemma_reach_from(old, h, i, h1, new, n);
    } else {
        lemma_ext_refl(old.log);
    }
    n
}

/// No key phase, none after a datagram.
proof fn lemma_no_kp(d: SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>)
    ensures
        rfc_protect_datagram_kp(d, keys, None).1 is None,
{
}

/// `h` to `h1` by our update, `h1` to `n` by the seals.
proof fn lemma_reach_from(old: SpecQuicServer, h: KpHist, i: SpecQuicServer, h1: KpHist, new: SpecQuicServer, n: KpHist)
    requires
        key_hist_ok(old, h),
        key_moved(old, h, i, h1),
        old.kp is Some,
        i.kp is Some,
        new.kp is Some ==> kp_hist_of(new.kp, n) && tx_logged(n, new.v_conn_spec().v_out_log()),
        n == h1 || kp_reach(h1, n),
        i.log == old.log,
        new.log == i.log,
        crypto_carried(new.v_conn_spec()),
    ensures
        key_moved(old, h, new, n),
{
    lemma_ext_refl(old.log);
    if new.kp is Some && n != h1 {
        lemma_kp_reach_trans(h, h1, n);
        lemma_installed_reach(old.log, h, new.log, n);
    }
}

proof fn lemma_initiate_conn(old: SpecQuicServer, now: u64)
    ensures
        qs_initiate(old, now).h3s == old.h3s,
        (qs_initiate(old, now).kp is Some) == (old.kp is Some),
{
}

proof fn lemma_close_log(i: SpecQuicServer, m: SpecQuicServer, now: u64)
    requires
        qs_aead_close(i, m, now),
    ensures
        m.v_conn_spec().v_out_log() == i.v_conn_spec().v_out_log(),
{
}

proof fn lemma_receive_carried(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        key_carried(old, new),
{
    assert forall|h: KpHist| #[trigger] key_hist_ok(old, h) implies exists|n: KpHist| #[trigger] key_moved(old, h, new, n) by {
        let n = lemma_receive_moved(old, d, path, now, r, new, ev, h);
    }
}

proof fn lemma_timeout_carried(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        key_carried(old, new),
{
    assert forall|h: KpHist| #[trigger] key_hist_ok(old, h) implies exists|n: KpHist| #[trigger] key_moved(old, h, new, n) by {
        let n = lemma_timeout_moved(old, now, rand, new, ev, h);
    }
}

proof fn lemma_pump_carried(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        key_carried(old, new),
{
    assert forall|h: KpHist| #[trigger] key_hist_ok(old, h) implies exists|n: KpHist| #[trigger] key_moved(old, h, new, n) by {
        let n = lemma_pump_moved(old, now, r, new, ev, p, h);
    }
}

proof fn lemma_transmit_carried(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        key_carried(old, new),
{
    assert forall|h: KpHist| #[trigger] key_hist_ok(old, h) implies exists|n: KpHist| #[trigger] key_moved(old, h, new, n) by {
        let n = lemma_transmit_moved(old, now, new, p, o, h);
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

/// Every `QuicServerApi` step carries the key phase's history (RFC 9001 §5.5, §6.1, §6.4 over the connection's life).
pub proof fn lemma_key_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>| #[trigger]
            accepted_ok(d, path, now, r, tp, Some(new), ev) ==> key_started(new),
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
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> key_carried(old, new),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> key_carried(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> key_carried(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> key_carried(old, new),
{
    hide(key_carried);
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>| #[trigger]
        accepted_ok(d, path, now, r, tp, Some(new), ev) implies key_started(new) by {
        lemma_accept_started(d, path, now, r, tp, new, ev);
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

proof fn lemma_kept_carried(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_h3s_only(a, b),
        log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log()),
        crypto_step(a.v_conn_spec(), b.v_conn_spec()),
    ensures
        key_carried(a, b),
{
    assert forall|h: KpHist| #[trigger] key_hist_ok(a, h) implies exists|n: KpHist| #[trigger] key_moved(a, h, b, n) by {
        lemma_kept_moved(a, h, b);
    }
}

} // verus!

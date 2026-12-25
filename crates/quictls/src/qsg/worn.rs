//! How many packets a 1-RTT key has sealed, across the server's calls (RFC 9001 §6.6, master clause D4): no call takes a packet off the
//! count, or goes back a generation (`worn_on`). A count starts anew only under a new key.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rans::*;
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

verus! {

/// The 1-RTT keys held are ones installed.
pub open spec fn kept_of(v: SpecQuicServer) -> bool {
    v.kp is Some ==> installed(v.log, Level::OneRtt)
}

/// From `a` to `b` the count under the key in use did not fall, unless the key is newer; and keys forgotten do not come back.
#[verifier::opaque]
pub open spec fn worn_on(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    kept_of(a) ==> {
        &&& kept_of(b)
        &&& installed(a.log, Level::OneRtt) ==> installed(b.log, Level::OneRtt)
        &&& b.kp matches Some(y) ==> match a.kp {
            Some(x) => y.gen == x.gen && x.sent <= y.sent || x.gen < y.gen,
            None => !installed(a.log, Level::OneRtt),
        }
    }
}

pub proof fn lemma_worn_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        worn_on(a, b),
        worn_on(b, c),
    ensures
        worn_on(a, c),
{
    reveal(worn_on);
}

pub proof fn lemma_worn_refl(a: SpecQuicServer)
    ensures
        worn_on(a, a),
{
    reveal(worn_on);
}

pub(super) proof fn lemma_installed_on(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        installed(a, Level::OneRtt) ==> installed(b, Level::OneRtt),
{
    reveal(installed);
    reveal(log_ext);
    if installed(a, Level::OneRtt) {
        let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt);
        assert(b[i] == a[i]);
        assert(installs(b, i, Level::OneRtt));
    }
}

/// The key phase kept or forgotten.
proof fn lemma_worn_same(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.kp == a.kp || b.kp is None,
        b.log == a.log,
    ensures
        worn_on(a, b),
{
    reveal(worn_on);
}

pub(super) proof fn lemma_worn_glue(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        worn_on(a, b),
{
    reveal(worn_on);
    lemma_installed_on(a.log, b.log);
    if a.kp is None && b.kp is Some {
        reveal(one_rtt_from);
        reveal(installed);
        let (k, s) = (b.keys[2]->Some_0, b.sec->Some_0);
        let i = choose|i: int| #[trigger] installs(b.log, i, Level::OneRtt) && k == crate::api_spec::qs_held::entry_keys(b.log[i])
            && s == sec_next((b.log[i]->client, b.log[i]->server));
        assert(installs(b.log, i, Level::OneRtt));
    }
}

/// Packets opened: the key phase as it was, or the next.
proof fn lemma_worn_opened(a: SpecQuicServer, b: SpecQuicServer, nn: quic::aead::SpecKeyPair)
    requires
        super::kp::kp_moved(a.kp, b.kp, nn),
        log_ext(a.log, b.log),
    ensures
        worn_on(a, b),
{
    reveal(worn_on);
    lemma_installed_on(a.log, b.log);
}

proof fn lemma_worn_close(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        worn_on(a, b),
{
    lemma_worn_same(a, b);
}

pub(super) proof fn lemma_rx_goes(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
    ensures
        log_ext(a.log, b.log),
{
    reveal(rx_ext);
    reveal(rx_logged);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_worn_refed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        worn_on(a, b),
{
    reveal(h3s_step_refeed_kp);
    lemma_rx_goes(a, b, d);
    let c = a.h3s.conn;
    super::kp::lemma_rx_moved(d, rx_keys(seq![None, None, a.keys[2]], c.v_live(PacketKind::OneRtt)), a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
    assert(super::kp::kp_moved(a.kp, a.kp, qs_nn(a)));
    lemma_worn_opened(a, b, qs_nn(a));
}

/// The key phase that `receive_kp` leaves: as it was, or the next.
#[verifier::spinoff_prover]
proof fn lemma_received_moved(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        super::kp::kp_moved(a.kp, b.kp, qs_nn(a)),
{
    let c = a.h3s.conn;
    super::kp::lemma_rx_moved(d, rx_keys(a.keys, quic::api_spec::pipe_step::opens_1rtt(c)), a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
    assert(super::kp::kp_moved(a.kp, a.kp, qs_nn(a)));
    reveal(h3s_step_receive_kp);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_worn_received(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        worn_on(a, b),
{
    lemma_rx_goes(a, b, d);
    lemma_received_moved(a, b, d, path, now, rand);
    lemma_worn_opened(a, b, qs_nn(a));
}

#[verifier::spinoff_prover]
pub proof fn lemma_worn_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        worn_on(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_worn_received(old, s1, d, path, now, r.conn);
    lemma_worn_glue(s1, s2);
    lemma_worn_trans(old, s1, s2);
    if s2b != s2 || s3 != s2 {
        lemma_worn_refed(s2, s2b, d, path, now, r.refeed);
        lemma_worn_glue(s2b, s3);
        lemma_worn_trans(old, s2, s2b);
        lemma_worn_trans(old, s2b, s3);
    }
    lemma_worn_close(s3, s3c, now);
    lemma_worn_glue(s3c, new);
    lemma_worn_trans(old, s3, s3c);
    lemma_worn_trans(old, s3c, new);
}

#[verifier::spinoff_prover]
pub proof fn lemma_worn_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        worn_on(old, new),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_worn_glue(old, s2);
    if pump_refeeds(old, s2) {
        let (d, p) = old.stash->Some_0;
        lemma_worn_refed(s2, s2b, d, p, now, r.refeed);
        lemma_worn_glue(s2b, s3);
        lemma_worn_close(s3, s3c, now);
        lemma_worn_trans(old, s2, s2b);
        lemma_worn_trans(old, s2b, s3);
        lemma_worn_trans(old, s3, s3c);
    } else {
        lemma_worn_same(s2, s3c);
        lemma_worn_trans(old, s2, s3c);
    }
    lemma_worn_glue(s3c, new);
    lemma_worn_trans(old, s3c, new);
}

pub proof fn lemma_worn_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        worn_on(old, new),
{
    reveal(timeout_step);
    reveal(worn_on);
}

/// A call that opens and seals nothing (`qs_h3s_only`).
pub proof fn lemma_worn_h3s(old: SpecQuicServer, new: SpecQuicServer)
    requires
        qs_h3s_only(old, new),
    ensures
        worn_on(old, new),
{
    lemma_worn_same(old, new);
}

/// A connection begins with the keys it was given, if any.
pub proof fn lemma_worn_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        kept_of(q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    lemma_worn_glue(s1, s2);
    lemma_worn_glue(s2, q);
    lemma_worn_trans(s1, s2, q);
    reveal(worn_on);
}

/// The key that a transmit seals under goes on, whatever it seals.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        worn_on(old, qs_updated(old, now, p is Some)),
        worn_on(qs_updated(old, now, p is Some), new),
{
    reveal(transmit_step);
    let v = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(v, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    reveal(worn_on);
    assert(m.kp == v.kp && m.log == v.log);
    if p is Some {
        let l = new.v_conn_spec().v_out_log().last();
        super::kp::lemma_protect_keeps(l, m.keys, m.kp);
        if m.kp is Some {
            lemma_sent_up(l.packets, m.keys, m.kp->Some_0);
        }
    }
}

proof fn lemma_sent_up(ps: Seq<quic::datagram::SpecOutPacket>, keys: Seq<Option<quic::aead::SpecKeyPair>>, k: quic::api_spec::p4d::SpecKeyPhase)
    ensures
        protect_keyed_kp(ps, keys, k).1.gen == k.gen,
        k.sent <= protect_keyed_kp(ps, keys, k).1.sent,
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_sent_up(ps.drop_last(), keys, k);
    }
}

} // verus!

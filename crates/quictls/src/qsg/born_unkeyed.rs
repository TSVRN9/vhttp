//! A first datagram completes no handshake: it is opened under the Initial keys alone (RFC 9001 §5.2), TLS gives the Handshake keys only
//! after it, and the client's Finished comes at that level (§4.1.3).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::born_rtt::{lemma_born_mid, lemma_born_parts, lemma_born_step_side, lemma_born_unpack};
use quic::aead::SpecKeyPair;
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_fed::lemma_done_got;
use crate::api_spec::qs_heard::{heard, log_by};
use crate::api_spec::qs_held::{entry_keys, installs, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{born_logged, rx_ext, rx_from};
use crate::api_spec::qs_tls::{fold_ok, ran_ok};
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// TLS's step logs its calls, and no packet.
#[verifier::spinoff_prover]
proof fn lemma_step_by(a: SpecQuicServer, b: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(a, b, now, r, max),
    ensures
        log_by(a.log, b.log, None, r.tls),
{
}

/// The states in the middle of `accept`, and what they say.
#[verifier::spinoff_prover]
proof fn lemma_born_mid_parts(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (m: (SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        born_logged(m.0, d),
        qs_ensures_tls_step(m.0, m.1, now, r, d.len()),
        q.log == m.1.log,
{
    let (k, c, s1, s2) = lemma_born_mid(d, path, now, r, tp, q, ev);
    lemma_born_parts(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_unpack(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_step_side(d, path, now, r, tp, q, ev, k, c, s1, s2);
    assert(q.log == s2.log) by {
        reveal(qs_ensures_settle);
    }
    (s1, s2)
}

/// A born connection's log: its birth, then packets of the datagram.
#[verifier::spinoff_prover]
proof fn lemma_born_entries(s: SpecQuicServer, d: Seq<u8>)
    requires
        born_logged(s, d),
    ensures
        s.log.len() > 0 && s.log[0] is Born,
        rx_ext(seq![s.log[0]], s.log, d),
{
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    assert(rx_ext(a, s.log, d)) by {
        reveal(born_logged);
    }
    assert(s.log.len() > 0 && s.log[0] == a[0]) by {
        reveal(rx_ext);
        reveal(log_ext);
        assert(s.log.take(1)[0] == a[0]);
    }
    assert(seq![s.log[0]] =~= a);
}

/// The log `accept` returned is one the RFC allows and TLS's run.
#[verifier::spinoff_prover]
proof fn lemma_born_allowed(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        acts_ok(q.tls.cfg, q.tls.tp, q.log),
        fold_ok(q.log, q.tls),
{
    assert(acts_ok(q.tls.cfg, q.tls.tp, q.log) && ran_ok(q.log, q.tls)) by {
        reveal(accepted_ok);
    }
    assert(fold_ok(q.log, q.tls)) by {
        reveal(ran_ok);
    }
}

/// What `accept` returned: its log is one the RFC allows and TLS's run, and the datagram's packets come first in it.
#[verifier::spinoff_prover]
proof fn lemma_born_shape(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>) -> (a: Seq<TlsCall>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        acts_ok(q.tls.cfg, q.tls.tp, q.log),
        fold_ok(q.log, q.tls),
        a.len() > 0 && a[0] is Born,
        rx_ext(seq![a[0]], a, d),
        log_by(a, q.log, None, r.tls),
{
    lemma_born_allowed(d, path, now, r, tp, q, ev);
    let (s1, s2) = lemma_born_mid_parts(d, path, now, r, tp, q, ev);
    lemma_step_by(s1, s2, now, r, d.len());
    lemma_born_entries(s1, d);
    s1.log
}

/// A connection whose handshake is complete took a Handshake packet (RFC 9001 §4.1.3).
#[verifier::spinoff_prover]
pub proof fn lemma_complete_got(cfg: Seq<tls::config::SpecCertChain>, t: Seq<u8>, b: Seq<TlsCall>, tls: tls::api_spec::SpecTls)
    requires
        acts_ok(cfg, t, b),
        fold_ok(b, tls),
        tls.cfg == cfg,
        tls.tp == t,
        tls.hs.phase is Complete,
    ensures
        exists|pn: u64| #[trigger] was_got(b, PacketKind::Handshake, pn),
{
    assert(b.take(b.len() as int) =~= b);
    assert(done_at(cfg, t, b));
    lemma_done_got(cfg, t, b, b.len() as int);
}

/// The connection `accept` returns has not completed its handshake.
#[verifier::spinoff_prover]
pub proof fn lemma_born_incomplete(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        !(q.tls.hs.phase is Complete),
{
    let a = lemma_born_shape(d, path, now, r, tp, q, ev);
    let (cfg, t, b) = (q.tls.cfg, q.tls.tp, q.log);
    if q.tls.hs.phase is Complete {
        assert(b.take(b.len() as int) =~= b);
        assert(done_at(cfg, t, b));
        lemma_done_got(cfg, t, b, b.len() as int);
        let pn = choose|pn: u64| #[trigger] was_got(b, PacketKind::Handshake, pn);
        lemma_no_early_got(d, cfg, t, a, b, r.tls, pn);
    }
}

/// A Handshake packet was taken only after TLS gave the keys for it.
#[verifier::spinoff_prover]
proof fn lemma_got_keyed(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, b: Seq<TlsCall>, i: int) -> (j: int)
    requires
        acts_ok(cfg, tp, b),
        0 <= i < b.len(),
        b[i] matches TlsCall::Got { p, .. } && p.kind is Handshake,
    ensures
        0 <= j < i && b[j] is Installed,
{
    hide(crate::api_spec::qs_acts::removed);
    assert(may_follow(cfg, tp, b.take(i), b[i])) by {
        reveal(acts_ok);
    }
    let l = b.take(i);
    let (d, off, gn, seen, p) = match b[i] {
        TlsCall::Got { d, off, gen, seen, p } => (d, off, gen, seen, p),
        _ => arbitrary(),
    };
    assert(got_ok(cfg, tp, l, d, off, gn, seen, p));
    assert(exists|key: SpecKeyPair| #[trigger] key_is(l, p.kind, gn, key)) by {
        reveal(got_ok);
        reveal(may_take);
    }
    let key = choose|key: SpecKeyPair| #[trigger] key_is(l, p.kind, gn, key);
    let j = choose|j: int| #[trigger] installs(l, j, Level::Handshake) && key == entry_keys(l[j]);
    assert(0 <= j < i && l[j] == b[j]);
    j
}

/// No Handshake packet is in a log that is the datagram's packets and then TLS's calls.
#[verifier::spinoff_prover]
proof fn lemma_no_early_got(d: Seq<u8>, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, rt: Seq<u8>, pn: u64)
    requires
        acts_ok(cfg, tp, b),
        a.len() > 0 && a[0] is Born,
        rx_ext(seq![a[0]], a, d),
        log_by(a, b, None, rt),
    ensures
        !was_got(b, PacketKind::Handshake, pn),
{
    if was_got(b, PacketKind::Handshake, pn) {
        assert(exists|i: int| 0 <= i < b.len() && got_is(#[trigger] b[i], PacketKind::Handshake, pn)) by {
            reveal(was_got);
        }
        let i = choose|i: int| 0 <= i < b.len() && got_is(#[trigger] b[i], PacketKind::Handshake, pn);
        reveal(log_by);
        reveal(log_ext);
        assert(b.take(a.len() as int) == a);
        assert(i < a.len()) by {
            if i >= a.len() {
                assert(heard(b[i], a.len(), None, rt));
            }
        }
        let j = lemma_got_keyed(cfg, tp, b, i);
        assert(b.take(a.len() as int)[j] == b[j]);
        assert(a[j] is Installed);
        assert(rx_from(a[j], d)) by {
            reveal(rx_ext);
        }
    }
}

} // verus!

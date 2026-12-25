//! `master::received_ok`, one connection's side: a packet of a datagram that opens under a key of a life's acts is one that the connection it is the life
//! of tries that key on (`quictls::api_spec::qs_opens`), so its datagram's step met it (`quictls::api_spec::qs_met::met`): it is entered in the log, or
//! there is a reason why not. `heard.rs` has the other direction: a key the connection used is the acts'.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::slot_sound;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::slot_told;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::theorem::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::opened::unprotected_at;
use quic::conn::space_idx;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_drops::drops_told;
use quictls::api_spec::qs_held::*;
use quictls::api_spec::qs_met::{lemma_tried_met, met};
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

proof fn lemma_secrets_in(evs: Seq<SpecTlsEvent>, l: Level)
    requires
        secrets(evs, l) is Some,
    ensures
        exists|i: int| 0 <= i < evs.len() && #[trigger] spec_secrets_of(evs[i]) is Some,
    decreases evs.len(),
{
    let n = evs.len() - 1;
    if !(spec_secrets_of(evs[n]) is Some) {
        lemma_secrets_in(evs.drop_last(), l);
        let i = choose|i: int| 0 <= i < n && #[trigger] spec_secrets_of(evs.drop_last()[i]) is Some;
        assert(spec_secrets_of(evs[i]) is Some);
    }
}

/// An open connection installed the keys of each level that TLS gave secrets for.
#[verifier::spinoff_prover]
proof fn lemma_installed(q: SpecQuicServer, l: Level)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        ran_ok(q.log, q.tls),
        keys_given(q),
        secrets(tls_fold(q.tls.cfg, q.tls.tp, q.log).1, l) is Some,
        !(l is Initial),
    ensures
        installed(q.log, l),
{
    reveal(keys_given);
    reveal(ran_ok);
    lemma_once(q.tls.cfg, q.tls.tp, q.log);
    lemma_secrets_in(tls_fold(q.tls.cfg, q.tls.tp, q.log).1, l);
}

/// A key is there only of a level that TLS gave secrets for, and but for 1-RTT of generation 0 alone.
#[verifier::spinoff_prover]
proof fn lemma_key_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, g: nat)
    requires
        keys_of(h, cfg, l, a, k, g) is Some,
    ensures
        k is Handshake ==> secrets(tls(h, cfg, l, a).1, Level::Handshake) is Some,
        k is OneRtt ==> secrets(tls(h, cfg, l, a).1, Level::OneRtt) is Some,
        k is Initial ==> keys_of(h, cfg, l, a, k, g) == Some(quictls::keys::rfc_initial_keys(l.odcid)),
        !(k is OneRtt) ==> g == 0,
{
}

#[verifier::spinoff_prover]
proof fn lemma_key_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        slot_told(h, cfg, l, q),
        keys_given(q),
        keys_of(h, cfg, l, l.acts, k, g) == Some(key),
    ensures
        key_is(q.log, k, g, key),
{
    hide(keys_of);
    let log = q.log;
    reveal(told_by);
    assert(log.take(log.len() as int) =~= log);
    lemma_key_there(h, cfg, l, l.acts, k, g);
    assert(tls(h, cfg, l, l.acts) == tls_fold(cfg.chains, l.tp, log)) by {
        lemma_tls_raw(h, cfg, l, l.acts);
        lemma_fold_same(cfg.chains, l.tp, raw(h, l.acts), log);
    }
    match k {
        PacketKind::Initial => {},
        PacketKind::Handshake => {
            lemma_installed(q, Level::Handshake);
            let x = lemma_key_logged(log, k, g);
            lemma_keys(h, cfg, l, l.acts, log, log.len() as int, k, g, x);
        },
        PacketKind::OneRtt => {
            lemma_installed(q, Level::OneRtt);
            let x = lemma_key_logged(log, k, g);
            lemma_keys(h, cfg, l, l.acts, log, log.len() as int, k, g, x);
        },
    }
}

/// Keys the acts have not discarded, the log has not.
#[verifier::spinoff_prover]
pub proof fn lemma_not_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, k: PacketKind)
    requires
        norm(raw(h, a)) == norm(y),
        !discarded(h, cfg, l, a, k),
    ensures
        !gone(cfg.chains, l.tp, y, k),
        hs_complete(h, cfg, l, a) == done_at(cfg.chains, l.tp, y),
        largest_opened(a, k) == largest_got(y, k),
{
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    lemma_largest_raw(h, a, k);
    lemma_got_same(raw(h, a), y, k);
    if k is Initial && gone(cfg.chains, l.tp, y, k) {
        let pn = choose|pn: u64| was_got(y, PacketKind::Handshake, pn);
        lemma_got_same(raw(h, a), y, PacketKind::Handshake);
        assert(was_got(raw(h, a), PacketKind::Handshake, pn));
        lemma_opened_raw(h, a, PacketKind::Handshake, pn);
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake && p.pn == pn);
    }
}

/// The packet at `off` of `d` opens as `p` under the keys of kind `p.kind` and generation `g` that life `l` has, and which are not discarded; or it is
/// in error there, and `p` is its header.
#[verifier::opaque]
pub open spec fn opens_under(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool) -> bool {
    &&& packet_at(d, off)
    &&& keys_of(h, cfg, l, a, p.kind, g) is Some
    &&& !discarded(h, cfg, l, a, p.kind)
    &&& p.kind is OneRtt ==> hs_complete(h, cfg, l, a)
    &&& match unprotected(h, cfg, l, a, d, off, p.kind, g, largest_opened(a, p.kind)) {
        Ok((Some(x), _)) => x == p && !bad,
        Ok((None, _)) => false,
        Err((_, x)) => x == p && bad,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_key_ready(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        slot_told(h, cfg, l, q),
        slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        keys_of(h, cfg, l, l.acts, k, g) == Some(key),
        !discarded(h, cfg, l, l.acts, k),
    ensures
        opens_ready(q),
        q.keys.len() == 3,
        key_is(q.log, k, g, key),
        !gone(q.tls.cfg, q.tls.tp, q.log, k),
        hs_complete(h, cfg, l, l.acts) == done_at(q.tls.cfg, q.tls.tp, q.log),
        largest_opened(l.acts, k) == largest_got(q.log, k),
{
    hide(keys_of);
    hide(key_is);
    assert(quictls::api::qs_inv(q) && quic::api::conn::conn_inv(q.v_conn_spec()) && keys_given(q)) by {
        reveal(slot_sound);
    }
    lemma_opens_ready(q);
    lemma_key_is(h, cfg, l, q, k, g, key);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    lemma_not_gone(h, cfg, l, l.acts, q.log, k);
}

proof fn lemma_there(d: Seq<u8>, off: nat)
    requires
        packet_at(d, off),
    ensures
        quic::api_spec::opened::packet_at(d, off),
{
    let m = choose|m: nat| #[trigger] nth_off(d, m) == off;
    lemma_nth_off(d, m);
    assert(quic::api_spec::opened::nth_off(d, m) == off);
}

#[verifier::spinoff_prover]
proof fn lemma_life_tries(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        slot_told(h, cfg, l, q),
        slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
        p.kind is OneRtt ==> tries_here(q, d, off, g, keys_of(h, cfg, l, l.acts, p.kind, g)->0, largest_opened(l.acts, p.kind)),
    ensures
        tries_it(q, d, off, p, bad),
        q.keys.len() == 3,
{
    hide(keys_of);
    hide(key_is);
    hide(gone);
    hide(unprotected);
    hide(unprotected_at);
    reveal(opens_under);
    let (k, a) = (p.kind, l.acts);
    let key = keys_of(h, cfg, l, a, k, g)->0;
    lemma_key_ready(h, cfg, l, q, k, g, key);
    lemma_unprotect_same(h, cfg, l, a, d, off, k, g, largest_opened(a, k), key);
    lemma_there(d, off);
    lemma_named_tried(q, d, off, g, key, p, bad);
}

/// It is met by the connection whose life `l` is.
#[verifier::spinoff_prover]
pub proof fn lemma_life_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        slot_told(h, cfg, l, q),
        slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        drops_told(q, n, d, path, now),
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
        p.kind is OneRtt ==> tries_here(q, d, off, g, keys_of(h, cfg, l, l.acts, p.kind, g)->0, largest_opened(l.acts, p.kind)),
    ensures
        met(q, n, d, path, now, off, p, bad),
{
    lemma_life_tries(h, cfg, l, q, d, off, g, p, bad);
    lemma_tried_met(q, n, d, path, now, off, p, bad);
}

} // verus!

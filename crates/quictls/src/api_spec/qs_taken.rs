//! One datagram's entries in the log (`qs_acts`): the packets the connection processed, in order, then the one that closed it.
//! `lemma_took_run`: from a valid log they give a valid log, whose packets taken are those before and these.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_gen::*;
use super::qs_held::*;
use super::qs_rest::*;
#[cfg(verus_keep_ghost)]
use super::qs_link::rx_pkts;
use super::qs_ran::*;
use super::qs_tls::*;
use quic::api_spec::ld_run::LdRun;
use super::qs_view::*;
use super::qs_walk::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use quic::api_spec::refusals::{rec_tied, recs_plain};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_step_accept, conn_step_on_datagram};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::PassCx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes_flat::{in_turns, listed_offs, pipe_told};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::protect::{rfc_open_datagram, SpecRx};
#[cfg(verus_keep_ghost)]
use quic::tp::TransportParams;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{crypto_chunks, packet_refused, taken_crypto, taken_frames, took_pn};
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::conn_rx_run;
use quic::api_spec::conn_view::SpecConn;
use quic::frame::SpecFrame;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use tls::config::SpecCertChain;
use tls::flight::Level;
use tls::server::*;

verus! {

/// `p` at `off` of `d` is a packet that may be taken after the log `a`, `d` just taken up; a 1-RTT packet under the keys of number `gn`, which is
/// no later than `top`.
#[verifier::opaque]
pub open spec fn takes(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gn: nat, p: SpecPlain) -> bool {
    exists|gen: nat| #[trigger] got_ok(cfg, tp, a, d, off, gen, a.len(), p) && gen_is(gn, gen, p) && (p.kind is OneRtt ==> gen <= top)
}

/// The keys of `p`, if a 1-RTT packet, have the number `gn`.
pub open spec fn gen_is(gn: nat, gen: nat, p: SpecPlain) -> bool {
    p.kind is OneRtt ==> gen == gn
}

/// Its header `p`, for the connection error `code`.
#[verifier::opaque]
pub open spec fn refuses(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, gn: nat, code: u64, p: SpecPlain) -> bool {
    exists|off: nat, gen: nat| #[trigger] bad_ok(cfg, tp, a, d, off, gen, a.len(), code, p) && gen_is(gn, gen, p)
}

/// The entry of the packet `p`, which the walk found at `off` of `d`.
pub open spec fn got_entry(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gn: nat, p: SpecPlain) -> TlsCall {
    let gen = choose|gen: nat| #[trigger] got_ok(cfg, tp, a, d, off, gen, a.len(), p) && gen_is(gn, gen, p) && (p.kind is OneRtt ==> gen <= top);
    TlsCall::Got { d, off, gen, seen: a.len(), p }
}

pub open spec fn bad_entry(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, gn: nat, code: u64, p: SpecPlain) -> TlsCall {
    let (off, gen) = choose|off: nat, gen: nat| #[trigger] bad_ok(cfg, tp, a, d, off, gen, a.len(), code, p) && gen_is(gn, gen, p);
    TlsCall::Bad { d, off, gen, seen: a.len(), code, p }
}

/// The log after the packets of `ps` that `took` marks, packet `i` of them at `offs[i]` of `d`.
pub open spec fn got_run(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>) -> Seq<TlsCall>
    decreases took.len(),
{
    if took.len() == 0 {
        a
    } else {
        let r = got_run(top, cfg, tp, a, d, offs, gn, ps, took.drop_last());
        if took.last() { r.push(got_entry(top, cfg, tp, a, d, offs[took.len() - 1], gn, ps[took.len() - 1])) } else { r }
    }
}

/// The log `b` goes on from `a` by the packets of `ps` that the connection took in its step from `c0` to `c`, each at its place in `offs`.
#[verifier::opaque]
pub open spec fn placed_told(c0: SpecConn, c: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    offs: Seq<nat>, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    exists|took: Seq<bool>| #[trigger] quic::rfc_conn::conn_took_logged(c0, c, path, len, now, ps, e, took) && got_places(b) == got_places(a)
        + marked_off(offs, took)
}

/// The offsets of the packets that `took` marks.
pub open spec fn marked_off(offs: Seq<nat>, took: Seq<bool>) -> Seq<nat>
    decreases took.len(),
{
    if took.len() == 0 {
        Seq::empty()
    } else {
        let r = marked_off(offs, took.drop_last());
        if took.last() { r.push(offs[took.len() - 1]) } else { r }
    }
}

/// `b` is `a` and then packets taken from `d`.
#[verifier::opaque]
pub open spec fn gots_of(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>) -> bool {
    &&& log_ext(a, b)
    &&& forall|i: int| a.len() <= i < b.len() ==> got_from(#[trigger] b[i], d) && seen_from(b[i], a.len())
}

/// The datagram of the packet `e` was taken up when the log had `n` entries or more.
pub open spec fn seen_from(e: TlsCall, n: nat) -> bool {
    &&& e matches TlsCall::Got { seen, .. } ==> seen >= n
    &&& e matches TlsCall::Bad { seen, .. } ==> seen >= n
}

/// A packet taken is no TLS call.
proof fn lemma_fold_gots(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>)
    requires
        gots_of(a, b, d),
    ensures
        tls_fold(cfg, tp, b) == tls_fold(cfg, tp, a),
    decreases b.len(),
{
    hide(spec_on_crypto);
    reveal(gots_of);
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(gots_of(a, c, d)) by {
            assert forall|i: int| a.len() <= i < c.len() implies got_from(#[trigger] c[i], d) && seen_from(c[i], a.len()) by {
                assert(b[i] == c[i]);
            }
        }
        lemma_fold_gots(cfg, tp, a, c, d);
        assert(got_from(b[b.len() - 1], d));
    }
}

/// The keys of the log are the same after packets taken.
proof fn lemma_key_gots(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        gots_of(a, b, d),
        a.len() > 0,
        key_is(a, k, g, key),
    ensures
        key_is(b, k, g, key),
{
    hide(gen_keys);
    reveal(gots_of);
    reveal(log_ext);
    match k {
        PacketKind::Initial => {
            assert(b[0] == a[0]);
        },
        PacketKind::Handshake => {
            let i = choose|i: int| #[trigger] installs(a, i, Level::Handshake) && key == entry_keys(a[i]);
            assert(b[i] == a[i]);
            assert(installs(b, i, Level::Handshake));
        },
        PacketKind::OneRtt => {
            let i = choose|i: int| #[trigger]
                installs(a, i, Level::OneRtt) && key == gen_keys(a[i]->client, a[i]->server, g);
            assert(b[i] == a[i]);
            assert(installs(b, i, Level::OneRtt));
        },
    }
}

/// What may be taken when `d` is taken up may be after other packets of `d`, unless it was one of them.
proof fn lemma_take_later(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, p: SpecPlain,
    key: SpecKeyPair)
    requires
        a.len() > 0,
        gots_of(a, b, d),
        may_take(cfg, tp, a, d, off, gen, a.len(), p, key),
        !was_got(b, p.kind, p.pn),
    ensures
        may_take(cfg, tp, b, d, off, gen, a.len(), p, key),
        b.take(a.len() as int) == a.take(a.len() as int),
{
    hide(key_is);
    hide(gone);
    reveal(may_take);
    lemma_fold_gots(cfg, tp, a, b, d);
    lemma_key_gots(a, b, d, p.kind, gen, key);
    reveal(gots_of);
    reveal(log_ext);
    assert(b.take(a.len() as int) =~= a.take(a.len() as int));
}

pub proof fn lemma_got_later(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, off: nat, gn: nat, p: SpecPlain)
    requires
        a.len() > 0,
        gots_of(a, b, d),
        takes(top, cfg, tp, a, d, off, gn, p),
        !was_got(b, p.kind, p.pn),
    ensures
        may_follow(cfg, tp, b, got_entry(top, cfg, tp, a, d, off, gn, p)),
{
    hide(removed);
    reveal(takes);
    reveal(got_ok);
    let gen = choose|gen: nat| #[trigger] got_ok(cfg, tp, a, d, off, gen, a.len(), p) && gen_is(gn, gen, p) && (p.kind is OneRtt ==> gen <= top);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, a.len(), p, key) && (removed(a, d, off, a.len(), p.kind,
        key) matches Ok((Some(q), _)) && q == p);
    lemma_take_later(cfg, tp, a, b, d, off, gen, p, key);
    assert(removed(b, d, off, a.len(), p.kind, key) == removed(a, d, off, a.len(), p.kind, key)) by {
        reveal(removed);
    }
}

pub proof fn lemma_bad_later(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, gn: nat, code: u64, p: SpecPlain)
    requires
        a.len() > 0,
        gots_of(a, b, d),
        refuses(cfg, tp, a, d, gn, code, p),
        !was_got(b, p.kind, p.pn),
        p.kind is Initial ==> forall|pn: u64| !#[trigger] was_got(b, PacketKind::Handshake, pn),
    ensures
        may_follow(cfg, tp, b, bad_entry(cfg, tp, a, d, gn, code, p)),
{
    hide(removed);
    hide(is_bad);
    reveal(refuses);
    reveal(bad_ok);
    let (off, gen) = choose|off: nat, gen: nat| #[trigger] bad_ok(cfg, tp, a, d, off, gen, a.len(), code, p) && gen_is(gn, gen, p);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, a.len(), p, key) && is_bad(removed(a, d, off, a.len(), p.kind, key), gen, code,
        p);
    lemma_take_later(cfg, tp, a, b, d, off, gen, p, key);
    assert(removed(b, d, off, a.len(), p.kind, key) == removed(a, d, off, a.len(), p.kind, key)) by {
        reveal(removed);
    }
}

pub proof fn lemma_gots_refl(a: Seq<TlsCall>, d: Seq<u8>)
    ensures
        gots_of(a, a, d),
{
    reveal(gots_of);
    lemma_ext_refl(a);
}

/// The packets of `ps` marked by `took` are of `d`, at `offs`, none taken before, no two of one number: they give a valid log.
#[verifier::spinoff_prover]
pub proof fn lemma_took_run(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        acts_ok(cfg, tp, a),
        a.len() > 0,
        took.len() <= ps.len(),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> takes(top, cfg, tp, a, d, offs[i], gn, ps[i]) && !was_got(a, ps[i].kind, ps[i].pn),
        forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] ==> !(ps[i].kind == ps[j].kind
            && ps[i].pn == ps[j].pn),
    ensures
        ({
            let b = got_run(top, cfg, tp, a, d, offs, gn, ps, took);
            &&& acts_ok(cfg, tp, b)
            &&& gots_of(a, b, d)
            &&& got_places(b) == got_places(a) + marked_off(offs, took)
            &&& forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> was_got(a, k, pn) || took_pn(ps, took, k, pn)
            &&& forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(a, k) + taken_crypto(ps, took, k)
        }),
    decreases took.len(),
{
    hide(got_entry);
    hide(may_follow);
    let b = got_run(top, cfg, tp, a, d, offs, gn, ps, took);
    if took.len() == 0 {
        assert(got_places(a) + marked_off(offs, took) =~= got_places(a));
        lemma_gots_refl(a, d);
        assert forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(a, k) + taken_crypto(ps, took, k) by {
            assert(got_crypto(a, k) + Seq::<(nat, Seq<u8>)>::empty() =~= got_crypto(a, k));
        }
    } else {
        let t = took.drop_last();
        let n = took.len() - 1;
        let c = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies takes(top, cfg, tp, a, d, offs[i], gn, ps[i]) && !was_got(a, ps[i].kind, ps[i].pn) by {
            assert(took[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < t.len() && #[trigger] t[i] && #[trigger] t[j] implies !(ps[i].kind == ps[j].kind
            && ps[i].pn == ps[j].pn) by {
            assert(took[i] && took[j]);
        }
        lemma_took_run(top, cfg, tp, a, d, offs, gn, ps, t);
        assert forall|k: PacketKind, pn: u64| #[trigger] took_pn(ps, took, k, pn) <==> took_pn(ps, t, k, pn) || (took[n] && ps[n].kind == k
            && ps[n].pn == pn) by {
            if took_pn(ps, t, k, pn) {
                let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i] && ps[i].kind == k && ps[i].pn == pn;
                assert(took[i]);
            }
            if took_pn(ps, took, k, pn) {
                let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == k && ps[i].pn == pn;
                if i < n {
                    assert(t[i]);
                }
            }
        }
        if !took[n] {
            assert(marked_off(offs, took) =~= marked_off(offs, t));
        }
        if took[n] {
            let p = ps[n];
            let e = got_entry(top, cfg, tp, a, d, offs[n as int], gn, p);
            assert(!took_pn(ps, t, p.kind, p.pn)) by {
                if took_pn(ps, t, p.kind, p.pn) {
                    let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i] && ps[i].kind == p.kind && ps[i].pn == p.pn;
                    assert(took[i] && took[n]);
                }
            }
            lemma_got_later(top, cfg, tp, a, c, d, offs[n as int], gn, p);
            lemma_acts_push(cfg, tp, c, e);
            assert(e matches TlsCall::Got { d: x, p: q, seen, off, .. } && x == d && q == p && seen == a.len() && off == offs[n as int]) by {
                reveal(got_entry);
            }
            lemma_got_push(c, e);
            lemma_gots_push(a, c, d, e);
            assert(got_places(b) =~= got_places(a) + marked_off(offs, took));
            assert forall|k: PacketKind| #[trigger] got_crypto(b, k) == got_crypto(a, k) + taken_crypto(ps, took, k) by {
                assert(got_crypto(a, k) + taken_crypto(ps, t, k) + crypto_chunks(p.frames) =~= got_crypto(a, k) + (taken_crypto(ps, t, k)
                    + crypto_chunks(p.frames)));
                assert(got_crypto(c, k) + Seq::<(nat, Seq<u8>)>::empty() =~= got_crypto(c, k));
            }
        }
    }
}

proof fn lemma_gots_push(a: Seq<TlsCall>, c: Seq<TlsCall>, d: Seq<u8>, e: TlsCall)
    requires
        gots_of(a, c, d),
        got_from(e, d),
        seen_from(e, a.len()),
    ensures
        gots_of(a, c.push(e), d),
{
    reveal(gots_of);
    reveal(log_ext);
    let b = c.push(e);
    assert forall|i: int| 0 <= i < a.len() implies b[i] == #[trigger] a[i] by {
        assert(c[i] == a[i]);
    }
    assert forall|i: int| a.len() <= i < b.len() implies got_from(#[trigger] b[i], d) && seen_from(b[i], a.len()) by {
        if i < c.len() {
            assert(b[i] == c[i]);
        }
    }
}

/// The generation of the keys in use, before there are any the first.
pub open spec fn top_gen(kp: Option<SpecKeyPhase>) -> nat {
    match kp {
        Some(k) => k.gen,
        None => 0,
    }
}

/// `e`, if it is a 1-RTT packet taken, was under keys not newer than those of generation `top`.
pub open spec fn gen_by(e: TlsCall, top: nat) -> bool {
    e matches TlsCall::Got { gen, p, .. } ==> p.kind is OneRtt ==> gen <= top
}

/// The 1-RTT packets of `b` after `a` were under keys not newer than those of generation `top`.
#[verifier::opaque]
pub open spec fn gens_by(a: Seq<TlsCall>, b: Seq<TlsCall>, top: nat) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> gen_by(#[trigger] b[i], top)
}

/// A packet of `d` opened under the keys of generation `g`, taken or not: the client had begun that phase (RFC 9001 §6.2).
#[verifier::opaque]
pub open spec fn began(log: Seq<TlsCall>, d: Seq<u8>, g: nat) -> bool {
    exists|off: nat, seen: nat, key: SpecKeyPair| #[trigger] began_at(log, d, g, off, seen, key)
}

pub open spec fn began_at(log: Seq<TlsCall>, d: Seq<u8>, g: nat, off: nat, seen: nat, key: SpecKeyPair) -> bool {
    &&& packet_at(d, off)
    &&& seen <= log.len()
    &&& key_is(log, PacketKind::OneRtt, g, key)
    &&& removed(log, d, off, seen, PacketKind::OneRtt, key) matches Ok((p, _)) ==> p is Some
}

/// It stays so in a longer log.
pub proof fn lemma_began_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, g: nat)
    requires
        began(a, d, g),
        log_ext(a, b),
    ensures
        began(b, d, g),
{
    hide(gen_keys);
    reveal(began);
    reveal(log_ext);
    let (off, seen, key) = choose|off: nat, seen: nat, key: SpecKeyPair| #[trigger] began_at(a, d, g, off, seen, key);
    let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt) && key == gen_keys(a[i]->client, a[i]->server, g);
    assert(b[i] == a[i]);
    assert(installs(b, i, Level::OneRtt));
    assert(b.take(seen as int) =~= a.take(seen as int));
    assert(began_at(b, d, g, off, seen, key));
}

/// Header protection and AEAD gave `r`: a packet with the number `pn`, whether its payload is in order or not.
pub open spec fn numbered(r: Result<(Option<SpecPlain>, nat), (u64, SpecPlain)>, pn: u64) -> bool {
    match r {
        Ok((Some(p), _)) => p.pn == pn,
        Ok((None, _)) => false,
        Err((_, p)) => p.pn == pn,
    }
}

/// The 1-RTT packet of `d` has the number `pn` and opens under the keys of generation `g`, whether it was taken or not.
#[verifier::opaque]
pub open spec fn came_as(log: Seq<TlsCall>, d: Seq<u8>, g: nat, pn: u64) -> bool {
    exists|off: nat, seen: nat, key: SpecKeyPair| #[trigger] came_at(log, d, g, pn, off, seen, key)
}

pub open spec fn came_at(log: Seq<TlsCall>, d: Seq<u8>, g: nat, pn: u64, off: nat, seen: nat, key: SpecKeyPair) -> bool {
    &&& packet_at(d, off)
    &&& seen <= log.len()
    &&& key_is(log, PacketKind::OneRtt, g, key)
    &&& numbered(removed(log, d, off, seen, PacketKind::OneRtt, key), pn)
}

/// It stays so in a longer log.
#[verifier::spinoff_prover]
pub proof fn lemma_came_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, g: nat, pn: u64)
    requires
        came_as(a, d, g, pn),
        log_ext(a, b),
    ensures
        came_as(b, d, g, pn),
{
    hide(gen_keys);
    reveal(came_as);
    reveal(log_ext);
    let (off, seen, key) = choose|off: nat, seen: nat, key: SpecKeyPair| #[trigger] came_at(a, d, g, pn, off, seen, key);
    let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt) && key == gen_keys(a[i]->client, a[i]->server, g);
    assert(b[i] == a[i]);
    assert(installs(b, i, Level::OneRtt));
    assert(b.take(seen as int) =~= a.take(seen as int));
    assert(came_at(b, d, g, pn, off, seen, key));
}

/// The first number received in a phase that the client's update began is below those of the phase's other packets, until we acknowledge one; and no
/// packet recorded is of a phase after the one held.
pub open spec fn kp_low(kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(k) ==> {
        &&& k.unacked_update is Some ==> (k.first_rx matches Some(f) && forall|z: (u64, nat)| #[trigger] k.rx.contains(z) && z.1 == k.gen ==> f <= z.0)
        &&& forall|z: (u64, nat)| #[trigger] k.rx.contains(z) ==> z.1 <= k.gen
    }
}

/// The key phase's record `y` of the packets that opened is `x`, or that and one more, `d`'s.
pub open spec fn rx_led(x: Seq<(u64, nat)>, y: Seq<(u64, nat)>, log: Seq<TlsCall>, d: Seq<u8>) -> bool {
    y == x || y.len() > 0 && y == x.push(y.last()) && came_as(log, d, y.last().1, y.last().0)
}

/// The key phase `n` came from `o` by the datagram `d`: the same, or the next, which the client began in `d`; and what it recorded of `d`.
pub open spec fn kp_led(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, log: Seq<TlsCall>, d: Seq<u8>) -> bool {
    match (o, n) {
        (None, None) => true,
        (Some(a), Some(b)) => (kp_same(a, b) || kp_turned(a, b) && began(log, d, b.gen)) && rx_led(a.rx, b.rx, log, d),
        _ => false,
    }
}

/// Those of a run.
pub proof fn lemma_run_gens(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> takes(top, cfg, tp, a, d, offs[i], gn, ps[i]),
    ensures
        gens_by(a, got_run(top, cfg, tp, a, d, offs, gn, ps, took), top),
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).len() >= a.len(),
    decreases took.len(),
{
    reveal(gens_by);
    if took.len() > 0 {
        let t = took.drop_last();
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies takes(top, cfg, tp, a, d, offs[i], gn, ps[i]) by {
            assert(took[i]);
        }
        lemma_run_gens(top, cfg, tp, a, d, offs, gn, ps, t);
        let (r, b) = (got_run(top, cfg, tp, a, d, offs, gn, ps, t), got_run(top, cfg, tp, a, d, offs, gn, ps, took));
        let n = took.len() - 1;
        assert(took[n] ==> gen_by(got_entry(top, cfg, tp, a, d, offs[n as int], gn, ps[n]), top)) by {
            reveal(takes);
        }
        assert forall|i: int| a.len() <= i < b.len() implies gen_by(#[trigger] b[i], top) by {
            if i < r.len() {
                assert(b[i] == r[i]);
            }
        }
    }
}

/// Of the packets that `b` has after `a`, one taken is the first: none was taken or refused before it.
#[verifier::opaque]
pub open spec fn one_got(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|k: int, i: int| a.len() <= k < i < b.len() && (#[trigger] b[i]) is Got ==> !((#[trigger] b[k]) is Got || b[k] is Bad)
}

/// `b` is `a` and then packets of `d`, taken or refused.
#[verifier::opaque]
pub open spec fn rx_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>) -> bool {
    &&& log_ext(a, b)
    &&& forall|i: int| a.len() <= i < b.len() ==> rx_from(#[trigger] b[i], d) && seen_from(b[i], a.len())
}

/// Entry `e` is a packet of `d`, taken or refused.
pub open spec fn rx_from(e: TlsCall, d: Seq<u8>) -> bool {
    ||| got_from(e, d)
    ||| e matches TlsCall::Bad { d: x, .. } && x == d
}

/// The frames of the packets that the entries of `log` from the `n`th on took, in order.
pub open spec fn got_frames(log: Seq<TlsCall>, n: int) -> Seq<SpecFrame>
    decreases log.len(),
{
    if log.len() <= n || log.len() == 0 {
        Seq::empty()
    } else {
        got_frames(log.drop_last(), n) + match log.last() {
            TlsCall::Got { p, .. } => p.frames,
            _ => Seq::empty(),
        }
    }
}

/// The streams of an accepted connection, now `c`, took the frames of the packets of `log`, each once and in order, and no other
/// (`conn_rx_run`): it had none when it was accepted.
#[verifier::opaque]
pub open spec fn streams_took_log(c: SpecConn, log: Seq<TlsCall>) -> bool {
    exists|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, c, got_frames(log, 0))
}

/// Entry `e` is why a connection that had sent `sent` closed with `code`: a packet's frames, or the packet itself.
pub open spec fn closes_for(sent: Seq<quic::datagram::SpecOutDatagram>, e: TlsCall, code: u64) -> bool {
    ||| e matches TlsCall::Got { p, .. } && packet_refused(sent, p, code)
    ||| e matches TlsCall::Bad { code: x, .. } && x == code
}

/// The log over the datagram `d`, from `o` to `n`: entries of `d` only, each addressed to us and in its keys' order
/// (`rest_logged`), under keys not newer than those `n` has in use, and if the datagram closed the connection, the reason. The records of packet
/// numbers that `d`'s packets were held against are the log's, and the log's packets those processed (`qs_drops::lemma_receive_drops`
/// reads the drops off them).
#[verifier::opaque]
pub open spec fn rx_logged(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>) -> bool {
    &&& rx_ext(o.log, n.log, d)
    &&& rest_logged(o.kp, n.kp, n.h3s.conn, o.log, n.log)
    &&& gens_by(o.log, n.log, top_gen(n.kp))
    &&& n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open
    // the key phase, whatever became of the connection
    &&& kp_led(o.kp, n.kp, n.log, d)
    &&& kp_low(o.kp) ==> kp_low(n.kp)
    // RFC 9002 A.7: loss recovery took the ACK frames of the packets entered, and no other.
    &&& conn_ran(o.h3s.conn.ld, n.h3s.conn, o.log, n.log)
    // ... and of the packet that ended the connection the first few, or all.
    &&& conn_cut(o.h3s.conn, n.h3s.conn, o.log, n.log)
    // the streams took the frames of the packets entered, and no other
    &&& conn_rx_run(o.h3s.conn, n.h3s.conn, got_frames(n.log, o.log.len() as int))
    &&& n.h3s.conn.v_client_scid_spec() == o.h3s.conn.v_client_scid_spec()
    // a connection that had ended enters nothing
    &&& !(o.h3s.conn.v_phase_spec() is Open) ==> n.log == o.log
    // what the connection processed is entered, each packet once
    &&& super::qs_link::pkts_told(o) ==> super::qs_link::pkts_told(n)
    &&& o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing ==> (n.h3s.conn.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0
        && reason_in(o.h3s.conn.v_out_log(), o.log, n.log, c) && closed_told(n.h3s.conn, o.log, n.log, c))
    // ... also where the token at the datagram's end drained it, with the CONNECTION_CLOSE unsent
    &&& drain_told(o, n.h3s.conn, n.log)
    &&& recs_told(o, n)
}

/// The records of packet numbers an open `o` holds packets against are its logs', and the log's packets are those processed.
#[verifier::opaque]
pub open spec fn recs_told(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& o.keys.len() == 3
    &&& o.h3s.conn.v_phase_spec() is Open ==> rec_tied(o.h3s.conn) && recs_plain(o.h3s.conn)
    &&& rx_pkts(o.h3s.conn) == got_pkts(o.log) && rx_pkts(n.h3s.conn) == got_pkts(n.log)
}

/// `sent` and the log's new entries give the reason a connection closed.
pub open spec fn reason_in(sent: Seq<quic::datagram::SpecOutDatagram>, a: Seq<TlsCall>, b: Seq<TlsCall>, code: u64) -> bool {
    exists|i: int| a.len() <= i < b.len() && closes_for(sent, #[trigger] b[i], code)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// The end of a datagram drained `c`, which its packets had closed for an error first: it drains from an open `o` with a CONNECTION_CLOSE
/// unsent, and none of the peer's. The reason is told all the same, by `o`'s log and the entries `b` has more.
pub open spec fn drain_told(o: SpecQuicServer, c: SpecConn, b: Seq<TlsCall>) -> bool {
    o.h3s.conn.v_phase_spec() is Open && c.v_phase_spec() is Draining && c.v_close_spec() is Some && !crate::resets::peer_closed(o.h3s.conn, c)
        ==> (c.v_close_spec() matches Some((app, x, w)) && !app && w.len() == 0 && reason_in(o.h3s.conn.v_out_log(), o.log, b, x)
        && closed_told(c, o.log, b, x))
}

/// Why packets closed the connection `c` with `code`: a frame of the last one it took (`frame_ended`), or the packet refused that
/// the log's new entries have.
#[verifier::opaque]
pub open spec fn closed_told(c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>, code: u64) -> bool {
    quic::rfc_conn::frame_ended(c) || exists|i: int| a.len() <= i < b.len() && (#[trigger] b[i] matches TlsCall::Bad { code: x, .. } && x == code)
}

/// The first entry after the birth is the packet the connection was accepted for, an Initial for the ID `od`: taken, or the
/// connection closed for it (RFC 9000 §12.4). A connection is made for no packet that it then drops.
#[verifier::opaque]
pub open spec fn first_entry(log: Seq<TlsCall>, od: Seq<u8>) -> bool {
    log.len() > 1 && match log[1] {
        TlsCall::Got { p, .. } => p.kind is Initial && p.dcid == od,
        TlsCall::Bad { p, code, .. } => p.kind is Initial && p.dcid == od && code != quic::codes::KEY_UPDATE_ERROR,
        _ => false,
    }
}

// ---- the walk over the datagram that starts a connection -------------------------------------------------------------------

/// Its keys: those of the client's first Initial, and no others.
#[verifier::opaque]
pub open spec fn born_keys(d: Seq<u8>) -> Seq<Option<SpecKeyPair>> {
    seq![Some(crate::keys::rfc_initial_keys(crate::cids::initial_od(d)->0)), None, None]
}

/// No packet number read yet.
pub open spec fn born_largest() -> Seq<Option<u64>> {
    seq![None::<u64>, None, None]
}

/// What the walk makes of it.
#[verifier::opaque]
pub open spec fn born_rx(d: Seq<u8>) -> SpecRx {
    rfc_open_datagram(d, born_keys(d), born_largest())
}

/// What the passes over `d` are given: `born_keys`, and the call's path, time and random bytes.
pub open spec fn born_cx(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>) -> PassCx {
    accept_cx(d, path, now, rand, born_keys(d), born_keys(d)[0]->Some_0)
}

/// All that `d` lists for the connection it starts.
pub open spec fn born_all(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>) -> Seq<(SpecPlain, bool)> {
    in_turns(born_cx(d, path, now, rand), born_rx(d), None, accept_failed(d, born_keys(d)))
}

/// The connection `c0` was accepted and took `d` to `c`, the listed packets that `took` marks logged at their places in `log`.
#[verifier::opaque]
pub open spec fn born_took(c0: SpecConn, c: SpecConn, log: Seq<TlsCall>, d: Seq<u8>, f: SpecPlain, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    took: Seq<bool>) -> bool {
    let (rx, all) = (born_rx(d), born_all(d, path, now, rand));
    &&& conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0))
    &&& rx.packets.len() > 0 || rx.error is Some
    &&& all.len() > 0 && f == all[0].0
    &&& crate::cids::initial_od(d) == Some(f.dcid)
    &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
    &&& pipe_told(c0, c, path, d.len() as usize, quic::rfc_conn::rx_time(c0, now), all, took)
    &&& c.v_phase_spec() is Open ==> took.len() == all.len()
    &&& got_places(log) == marked_off(listed_offs(born_cx(d, path, now, rand), None, 0), took)
}

#[verifier::opaque]
pub open spec fn born_walked(c: SpecConn, log: Seq<TlsCall>, d: Seq<u8>) -> bool {
    exists|c0: SpecConn, f: SpecPlain, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, took: Seq<bool>| #[trigger] born_took(c0, c, log, d, f, path, now, rand, tp, took)
}

/// The log of the connection the client's datagram `d` opened, before TLS's first step: its first Destination Connection
/// ID, then `d`'s packets; and why it closed, if it did.
#[verifier::opaque]
pub open spec fn born_logged(n: SpecQuicServer, d: Seq<u8>) -> bool {
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    let c = n.h3s.conn;
    &&& rx_ext(a, n.log, d)
    &&& rest_logged(None, None, c, a, n.log)
    // Loss recovery took the ACK frames of those packets, from its start on some path.
    &&& c.v_phase_spec() is Open ==> exists|q: u64| #[trigger] conn_ran(LdRun { first: q, steps: Seq::empty() }, c, a, n.log)
    &&& !(c.v_phase_spec() is Open) ==> exists|o: LdRun| o.steps.len() == 0 && #[trigger] log_cut(o, c.ld, n.log, 1, c.v_now_spec())
    &&& first_entry(n.log, crate::cids::initial_od(d)->Some_0)
    &&& streams_took_log(c, n.log)
    &&& c.v_client_scid_spec() == scid_of(n.log)
    &&& super::qs_link::pkts_told(n)
    // ... at the places where the walk took them
    &&& born_walked(c, n.log, d)
    &&& c.v_phase_spec() is Closing ==> (c.v_close_spec() matches Some((app, x, w)) && !app && w.len() == 0 && reason_in(Seq::empty(), a, n.log, x)
        && closed_told(c, a, n.log, x))
}

/// No entry since the `n`th is a packet taken.
pub proof fn lemma_got_frames_none(log: Seq<TlsCall>, n: int)
    requires
        0 <= n,
        forall|i: int| n <= i < log.len() ==> !(#[trigger] log[i] is Got),
    ensures
        got_frames(log, n) == Seq::<SpecFrame>::empty(),
    decreases log.len(),
{
    if !(log.len() <= n || log.len() == 0) {
        assert forall|i: int| n <= i < log.drop_last().len() implies !(#[trigger] log.drop_last()[i] is Got) by {
            assert(log[i] == log.drop_last()[i]);
        }
        lemma_got_frames_none(log.drop_last(), n);
        assert(log.last() == log[log.len() - 1]);
        assert(got_frames(log, n) =~= Seq::<SpecFrame>::empty());
    }
}

/// TLS's entries take no frame.
pub proof fn lemma_got_frames_tls(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        no_rx(a, b),
    ensures
        got_frames(b, a.len() as int) == Seq::<SpecFrame>::empty(),
{
    reveal(no_rx);
    assert forall|i: int| a.len() <= i < b.len() implies !(#[trigger] b[i] is Got) by {
        assert(is_tls(b[i]));
    }
    lemma_got_frames_none(b, a.len() as int);
}

/// The frames since the `n`th entry are those up to `b`, then those since.
pub proof fn lemma_got_frames_cat(b: Seq<TlsCall>, c: Seq<TlsCall>, n: int)
    requires
        log_ext(b, c),
        0 <= n <= b.len(),
    ensures
        got_frames(c, n) == got_frames(b, n) + got_frames(c, b.len() as int),
    decreases c.len(),
{
    reveal(log_ext);
    if c.len() <= b.len() {
        assert(c =~= b);
        assert(got_frames(b, n) + Seq::<SpecFrame>::empty() =~= got_frames(b, n));
    } else {
        let d = c.drop_last();
        assert(log_ext(b, d)) by {
            assert(d.take(b.len() as int) =~= c.take(b.len() as int));
        }
        lemma_got_frames_cat(b, d, n);
        let x = match c.last() {
            TlsCall::Got { p, .. } => p.frames,
            _ => Seq::empty(),
        };
        assert((got_frames(b, n) + got_frames(d, b.len() as int)) + x =~= got_frames(b, n) + (got_frames(d, b.len() as int) + x));
    }
}

/// The run's entries carry the frames of the packets it took.
pub proof fn lemma_run_frames(top: nat, cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, offs: Seq<nat>, gn: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        got_run(top, cfg, tp, a, d, offs, gn, ps, took).len() >= a.len(),
        got_frames(got_run(top, cfg, tp, a, d, offs, gn, ps, took), a.len() as int) == taken_frames(ps, took),
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_run_frames(top, cfg, tp, a, d, offs, gn, ps, t);
        let r = got_run(top, cfg, tp, a, d, offs, gn, ps, t);
        if took.last() {
            let e = got_entry(top, cfg, tp, a, d, offs[took.len() - 1], gn, ps[took.len() - 1]);
            assert(r.push(e).drop_last() =~= r);
            assert(e is Got && e->Got_p == ps[took.len() - 1]);
        }
    }
}

/// `streams_took_log` after a step whose new entries carry the frames it took.
pub proof fn lemma_streams_took_step(o: SpecConn, c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        streams_took_log(o, a),
        log_ext(a, b),
        conn_rx_run(o, c, got_frames(b, a.len() as int)),
    ensures
        streams_took_log(c, b),
{
    reveal(streams_took_log);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, o, got_frames(a, 0));
    quic::api_spec::conn_rx::lemma_rx_run_trans(c0, o, c, got_frames(a, 0), got_frames(b, a.len() as int));
    lemma_got_frames_cat(a, b, 0);
}

} // verus!

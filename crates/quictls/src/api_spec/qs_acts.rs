//! What a connection's log says of the packets it took (RFC 9001 §4.9, §5, §6; RFC 9000 §12.3): each is a packet of a datagram
//! received, opened under this connection's keys of its kind and key generation, before those keys were discarded, once, and a
//! 1-RTT one only after the handshake completed. Everything is read off the log: no state of the implementation is named.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::qs_fed::level_left;
use super::qs_gen::*;
use super::qs_held::*;
use super::qs_tls::*;
use crate::glue::*;
use crate::keys::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::opened::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::kp_bit;
use quic::cid::LOCAL_CID_LEN;
use quic::codes::KEY_UPDATE_ERROR;
#[cfg(verus_keep_ghost)]
use quic::conn::crypto_chunks;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::reassembly::rfc_carries;
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

/// `e` is packet `pn` of kind `k`, taken.
pub open spec fn got_is(e: TlsCall, k: PacketKind, pn: u64) -> bool {
    e matches TlsCall::Got { p, .. } && p.kind == k && p.pn == pn
}

#[verifier::opaque]
pub open spec fn was_got(log: Seq<TlsCall>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < log.len() && got_is(#[trigger] log[i], k, pn)
}

/// The largest packet number of `k` taken (RFC 9000 A.3).
pub open spec fn largest_got(log: Seq<TlsCall>, k: PacketKind) -> Option<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else {
        let r = largest_got(log.drop_last(), k);
        match log.last() {
            TlsCall::Got { p, .. } if p.kind == k && (r matches Some(m) ==> m < p.pn) => Some(p.pn),
            _ => r,
        }
    }
}

/// The CRYPTO frames of the packets of `k` taken, in order.
pub open spec fn got_crypto(log: Seq<TlsCall>, k: PacketKind) -> Seq<(nat, Seq<u8>)>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        got_crypto(log.drop_last(), k) + match log.last() {
            TlsCall::Got { p, .. } if p.kind == k => crypto_chunks(p.frames),
            _ => Seq::empty(),
        }
    }
}

/// The packets taken, in order.
pub open spec fn got_pkts(log: Seq<TlsCall>) -> Seq<SpecPlain>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        match log.last() {
            TlsCall::Got { p, .. } => got_pkts(log.drop_last()).push(p),
            _ => got_pkts(log.drop_last()),
        }
    }
}

/// The Destination Connection ID the client chose for its first Initial, or a Retry gave it.
pub open spec fn odcid_of(log: Seq<TlsCall>) -> Seq<u8> {
    log[0]->odcid
}

/// The Source Connection ID of the client's first packet, which its transport parameters name again (RFC 9000 §7.3).
pub open spec fn scid_of(log: Seq<TlsCall>) -> Seq<u8> {
    match log[1] {
        TlsCall::Got { p, .. } => p.scid,
        TlsCall::Bad { p, .. } => p.scid,
        _ => Seq::empty(),
    }
}

/// The handshake is complete: TLS's run over the calls so far ends there.
pub open spec fn done_at(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> bool {
    tls_fold(cfg, tp, log).0.phase is Complete
}

/// `key` is the connection's of kind `k` and generation `g` (RFC 9001 §5.1, §5.2, §6.1).
pub open spec fn key_is(log: Seq<TlsCall>, k: PacketKind, g: nat, key: SpecKeyPair) -> bool {
    match k {
        PacketKind::Initial => g == 0 && key == rfc_initial_keys(odcid_of(log)),
        PacketKind::Handshake => g == 0 && exists|i: int| #[trigger] installs(log, i, Level::Handshake) && key == entry_keys(log[i]),
        PacketKind::OneRtt => exists|i: int| #[trigger]
            installs(log, i, Level::OneRtt) && key == gen_keys(log[i]->client, log[i]->server, g),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
/// The keys of `k` are discarded.
pub open spec fn gone(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, k: PacketKind) -> bool {
    match k {
        PacketKind::Initial => exists|pn: u64| was_got(log, PacketKind::Handshake, pn),
        PacketKind::Handshake => done_at(cfg, tp, log),
        PacketKind::OneRtt => false,
    }
}

/// The Handshake packets of the log are all of the last datagram taken up: each packet entered after one was seen no later than it.
#[verifier::opaque]
pub open spec fn hs_last(log: Seq<TlsCall>) -> bool {
    forall|i: int, j: int| #![trigger log[i], log[j]] 0 <= i < j < log.len() && is_hs(log[i]) ==> seen_by(log[j], i as nat)
}

pub open spec fn is_hs(e: TlsCall) -> bool {
    e matches TlsCall::Got { p, .. } && p.kind is Handshake
}

/// The datagram of the packet `e`, if it is one, was taken up when the log had `n` entries or fewer.
pub open spec fn seen_by(e: TlsCall, n: nat) -> bool {
    &&& e matches TlsCall::Got { seen, .. } ==> seen <= n
    &&& e matches TlsCall::Bad { seen, .. } ==> seen <= n
}

/// The keys of `k` are in use after `log`. The Initial ones are also when the connection is over (`shut`) and the Handshake packet that
/// discards them is of the last datagram taken up: it is the packet that ended the connection, and quic keeps them for the close
/// (row mm-initial-close).
pub open spec fn in_use(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, k: PacketKind, shut: bool) -> bool {
    !gone(cfg, tp, log, k) || (k is Initial && shut && hs_last(log))
}

/// An entry that is no packet's.
pub proof fn lemma_hs_push(a: Seq<TlsCall>, e: TlsCall)
    requires
        hs_last(a),
        !(e is Got) && !(e is Bad),
    ensures
        hs_last(a.push(e)),
{
    reveal(hs_last);
    let b = a.push(e);
    assert forall|i: int, j: int| #![trigger b[i], b[j]] 0 <= i < j < b.len() && is_hs(b[i]) implies seen_by(b[j], i as nat) by {
        assert(b[i] == a[i]);
        if j < a.len() {
            assert(b[j] == a[j]);
        }
    }
}

/// With no Handshake packet in `a`, those of `b` after it are of the datagram taken up then.
pub proof fn lemma_hs_fresh(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        forall|pn: u64| !#[trigger] was_got(a, PacketKind::Handshake, pn),
        log_ext(a, b),
        forall|i: int| a.len() <= i < b.len() ==> seen_by(#[trigger] b[i], a.len()),
    ensures
        hs_last(b),
{
    reveal(hs_last);
    reveal(log_ext);
    reveal(was_got);
    assert forall|i: int, j: int| #![trigger b[i], b[j]] 0 <= i < j < b.len() && is_hs(b[i]) implies seen_by(b[j], i as nat) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            assert(got_is(a[i], PacketKind::Handshake, b[i]->Got_p.pn));
            assert(was_got(a, PacketKind::Handshake, b[i]->Got_p.pn));
        }
    }
}

/// Entry `e` is a packet taken from `d`.
pub open spec fn got_from(e: TlsCall, d: Seq<u8>) -> bool {
    e matches TlsCall::Got { d: x, .. } && x == d
}

/// The packet `p` at `off` of `d` may be taken or refused after the log `a`, under `key` of generation `gen`; `d` was taken up
/// when the log had `seen` entries, and what came since is `d`'s.
#[verifier::opaque]
pub open spec fn may_take(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain,
    key: SpecKeyPair) -> bool {
    &&& packet_at(d, off)
    &&& seen <= a.len()
    &&& forall|i: int| seen <= i < a.len() ==> got_from(#[trigger] a[i], d)
    &&& key_is(a, p.kind, gen, key)
    &&& !gone(cfg, tp, a.take(seen as int), p.kind)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# A receiver MUST discard a newly unprotected packet unless it is
    //# certain that it has not processed another packet with the same packet
    //# number from the same packet number space.
    &&& !was_got(a, p.kind, p.pn)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
    //# Endpoints in either role MUST NOT decrypt 1-RTT packets from
    //# their peer prior to completing the handshake.
    &&& p.kind is OneRtt ==> done_at(cfg, tp, a) && kp_bit(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, key.rx.hp) == (gen % 2 == 1)
}

/// RFC 9001 §5.3, §5.4 on the packet at `off` of `d`, its number decoded against the largest taken before `d`.
pub open spec fn removed(a: Seq<TlsCall>, d: Seq<u8>, off: nat, seen: nat, k: PacketKind, key: SpecKeyPair) -> Result<
    (Option<SpecPlain>, nat),
    (u64, SpecPlain),
> {
    unprotected_at(d, off, k, key, largest_got(a.take(seen as int), k))
}

#[verifier::opaque]
pub open spec fn got_ok(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain) -> bool {
    exists|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && (removed(a, d, off, seen, p.kind, key) matches Ok(
        (Some(q), _),
    ) && q == p)
}

/// Header protection and AEAD gave `r`: a connection error `code` for `p`, or, a key update before ours was acknowledged, KEY_UPDATE_ERROR (RFC 9001 §6.2).
pub open spec fn is_bad(r: Result<(Option<SpecPlain>, nat), (u64, SpecPlain)>, gen: nat, code: u64, p: SpecPlain) -> bool {
    ||| r == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((code, p))
    ||| code == KEY_UPDATE_ERROR && p.kind is OneRtt && gen > 0 && match r {
        Ok((Some(q), _)) => p == SpecPlain { frames: Seq::empty(), ..q },
        Ok((None, _)) => false,
        Err((_, q)) => p == q,
    }
}

#[verifier::opaque]
pub open spec fn bad_ok(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, code: u64,
    p: SpecPlain) -> bool {
    exists|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && is_bad(removed(a, d, off, seen, p.kind, key), gen, code, p)
}

/// The bytes TLS is given are the next of the client's stream at that level, as the packets taken carried it.
#[verifier::opaque]
pub open spec fn next_ok(a: Seq<TlsCall>, l: Level, data: Seq<u8>) -> bool {
    rfc_carries(got_crypto(a, level_kind(l)), read_of(a, l) + data)
}

/// Entry `e` may follow the log `a`.
pub open spec fn may_follow(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, e: TlsCall) -> bool {
    match e {
        TlsCall::Born { .. } => a.len() == 0,
        TlsCall::Got { d, off, gen, seen, p } => got_ok(cfg, tp, a, d, off, gen, seen, p),
        TlsCall::Bad { d, off, gen, seen, code, p } => bad_ok(cfg, tp, a, d, off, gen, seen, code, p),
        TlsCall::Fed { level, data, .. } => data.len() > 0 && !level_left(cfg, tp, a, level) && next_ok(a, level, data),
        TlsCall::Installed { level, client, server } => gave(cfg, tp, a, level, client, server),
        _ => true,
    }
}

/// TLS's run over the calls of `a` gave these secrets for `l` (RFC 9001 §4.1.4).
#[verifier::opaque]
pub open spec fn gave(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, l: Level, client: Seq<u8>, server: Seq<u8>) -> bool {
    tls_fold(cfg, tp, a).1.contains(SpecTlsEvent::Secrets { level: l, client, server })
}

/// Every entry of the log may follow those before it, from the connection's birth.
#[verifier::opaque]
pub open spec fn acts_ok(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> bool {
    &&& log.len() > 0 && log[0] is Born
    &&& forall|i: int| 0 <= i < log.len() ==> may_follow(cfg, tp, log.take(i), #[trigger] log[i])
}

/// The entries of `b` after `a` are TLS's: none is a packet's.
#[verifier::opaque]
pub open spec fn no_rx(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    &&& log_ext(a, b)
    &&& forall|i: int| a.len() <= i < b.len() ==> is_tls(#[trigger] b[i])
}

pub open spec fn is_tls(e: TlsCall) -> bool {
    e is Fed || e is KeyChange || e is Installed || e is Sent
}

pub proof fn lemma_no_rx_refl(a: Seq<TlsCall>)
    ensures
        no_rx(a, a),
{
    reveal(no_rx);
    lemma_ext_refl(a);
}

pub proof fn lemma_no_rx_push(a: Seq<TlsCall>, e: TlsCall)
    requires
        is_tls(e),
    ensures
        no_rx(a, a.push(e)),
{
    reveal(no_rx);
    lemma_ext_push(a, e);
}

pub proof fn lemma_no_rx_trans(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        no_rx(a, b),
        no_rx(b, c),
    ensures
        no_rx(a, c),
{
    reveal(no_rx);
    lemma_ext_trans(a, b, c);
    assert forall|i: int| a.len() <= i < c.len() implies is_tls(#[trigger] c[i]) by {
        if i < b.len() {
            reveal(log_ext);
            assert(c[i] == b[i]);
        }
    }
}

pub proof fn lemma_acts_born(cfg: Seq<SpecCertChain>, tp: Seq<u8>, odcid: Seq<u8>)
    ensures
        acts_ok(cfg, tp, seq![TlsCall::Born { odcid }]),
        odcid_of(seq![TlsCall::Born { odcid }]) == odcid,
{
    reveal(acts_ok);
}

pub proof fn lemma_acts_push(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, e: TlsCall)
    requires
        acts_ok(cfg, tp, a),
        may_follow(cfg, tp, a, e),
    ensures
        acts_ok(cfg, tp, a.push(e)),
        odcid_of(a.push(e)) == odcid_of(a),
{
    hide(may_follow);
    reveal(acts_ok);
    let b = a.push(e);
    assert forall|i: int| 0 <= i < b.len() implies may_follow(cfg, tp, b.take(i), #[trigger] b[i]) by {
        assert(b.take(i) =~= a.take(i));
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(a.take(i) =~= a);
        }
    }
}

/// What a push adds to the packets taken.
pub proof fn lemma_got_push(a: Seq<TlsCall>, e: TlsCall)
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] was_got(a.push(e), k, pn) <==> was_got(a, k, pn) || got_is(e, k, pn),
        !(e is Got) ==> forall|k: PacketKind| #[trigger] got_crypto(a.push(e), k) == got_crypto(a, k),
        e matches TlsCall::Got { p, .. } ==> forall|k: PacketKind| #[trigger]
            got_crypto(a.push(e), k) == got_crypto(a, k) + if p.kind == k { crypto_chunks(p.frames) } else { Seq::empty() },
        got_pkts(a.push(e)) == match e {
            TlsCall::Got { p, .. } => got_pkts(a).push(p),
            _ => got_pkts(a),
        },
{
    reveal(was_got);
    let b = a.push(e);
    assert(b.drop_last() =~= a);
    assert forall|k: PacketKind, pn: u64| #[trigger] was_got(b, k, pn) <==> was_got(a, k, pn) || got_is(e, k, pn) by {
        if was_got(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && got_is(#[trigger] a[i], k, pn);
            assert(b[i] == a[i]);
        }
        if got_is(e, k, pn) {
            assert(b[a.len() as int] == e);
        }
        if was_got(b, k, pn) {
            let i = choose|i: int| 0 <= i < b.len() && got_is(#[trigger] b[i], k, pn);
            if i < a.len() {
                assert(b[i] == a[i]);
            }
        }
    }
    assert forall|k: PacketKind| !(e is Got) implies #[trigger] got_crypto(b, k) == got_crypto(a, k) by {
        assert(got_crypto(a, k) + Seq::<(nat, Seq<u8>)>::empty() =~= got_crypto(a, k));
    }
}

/// `top` is the largest number of `k` taken.
pub open spec fn top_got(log: Seq<TlsCall>, k: PacketKind, top: Option<u64>) -> bool {
    match top {
        Some(m) => was_got(log, k, m) && forall|pn: u64| #[trigger] was_got(log, k, pn) ==> pn <= m,
        None => forall|pn: u64| !#[trigger] was_got(log, k, pn),
    }
}

pub proof fn lemma_largest_got(log: Seq<TlsCall>, k: PacketKind)
    ensures
        top_got(log, k, largest_got(log, k)),
    decreases log.len(),
{
    if log.len() == 0 {
        reveal(was_got);
    } else {
        let a = log.drop_last();
        lemma_largest_got(a, k);
        lemma_got_push(a, log.last());
        assert(a.push(log.last()) =~= log);
        assert forall|pn: u64| #[trigger] was_got(log, k, pn) <==> was_got(a, k, pn) || got_is(log.last(), k, pn) by {}
    }
}

pub proof fn lemma_top_unique(log: Seq<TlsCall>, k: PacketKind, x: Option<u64>)
    requires
        top_got(log, k, x),
    ensures
        x == largest_got(log, k),
{
    lemma_largest_got(log, k);
}

} // verus!

//! What the lives received (master clauses B1, C1, C2): the acts of a life are, act for entry, the packets and the calls of TLS
//! in its connection's log (`told_by`), so what `acts_ok` proves of the log is true of the life, read from the history's own
//! bytes (`acts_heard`).
//!
//! The log and the acts have other entries besides, each its own; `norm` keeps what both have, so that every fold over the one
//! is the fold over the other (`heard_fold.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::theorem::*;
use quic::codes::{KEY_UPDATE_ERROR, MIN_INITIAL_DATAGRAM};
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::kp_bit;
use quictls::api_spec::qs_acts::*;
use quictls::glue::TlsCall;
use tls::config::SpecCertChain;
use tls::flight::Level;

verus! {

/// An entry that a life has an act for: a packet taken, one refused, a call of TLS. A key update that came too early
/// (KEY_UPDATE_ERROR, RFC 9001 §6.2) is no `Refused` act: `errors.rs` justifies its close from the bytes.
pub open spec fn kept(e: TlsCall) -> bool {
    match e {
        TlsCall::Got { .. } | TlsCall::Fed { .. } => true,
        TlsCall::Bad { code, .. } => code != KEY_UPDATE_ERROR,
        _ => false,
    }
}

/// How many of `x` are kept.
pub open spec fn count(x: Seq<TlsCall>) -> nat
    decreases x.len(),
{
    if x.len() == 0 {
        0
    } else {
        count(x.drop_last()) + if kept(x.last()) {
            1nat
        } else {
            0
        }
    }
}

/// `e` with its datagram taken up after `s` kept entries, and nothing an act does not say.
pub open spec fn plain(e: TlsCall, s: nat) -> TlsCall {
    match e {
        TlsCall::Got { d, off, gen, p, .. } => TlsCall::Got { d, off, gen, seen: s, p },
        TlsCall::Bad { d, off, gen, code, p, .. } => TlsCall::Bad { d, off, gen, seen: s, code, p },
        TlsCall::Fed { level, data, rand, .. } => TlsCall::Fed { level, current: level, data, rand, out: None },
        _ => e,
    }
}

/// How many of the kept entries of `x` were there when the datagram of `e` was taken up.
pub open spec fn seen_in(x: Seq<TlsCall>, e: TlsCall) -> nat {
    match e {
        TlsCall::Got { seen, .. } | TlsCall::Bad { seen, .. } => if seen <= x.len() {
            count(x.take(seen as int))
        } else {
            0
        },
        _ => 0,
    }
}

/// The kept entries of `x`, in order.
pub open spec fn norm(x: Seq<TlsCall>) -> Seq<TlsCall>
    decreases x.len(),
{
    if x.len() == 0 {
        Seq::empty()
    } else if kept(x.last()) {
        norm(x.drop_last()).push(plain(x.last(), seen_in(x.drop_last(), x.last())))
    } else {
        norm(x.drop_last())
    }
}

/// Act `x` as an entry of a log; one that is no packet's and no call of TLS is an entry that is not kept.
pub open spec fn raw1(h: Seq<Ev>, x: Act) -> TlsCall {
    match x {
        Act::Opened { at, off, gen, seen, p } => TlsCall::Got { d: ev_data(h[at]), off, gen, seen, p },
        Act::Refused { at, off, gen, seen, p, code } => TlsCall::Bad { d: ev_data(h[at]), off, gen, seen, code, p },
        Act::Tls { level, data, rand } => TlsCall::Fed { level, current: level, data, rand: tls_rand(h, rand), out: None },
        _ => TlsCall::Sent { level: Level::Initial },
    }
}

pub open spec fn raw(h: Seq<Ev>, a: Seq<Act>) -> Seq<TlsCall> {
    Seq::new(a.len(), |i: int| raw1(h, a[i]))
}

pub open spec fn is_rx(x: Act) -> bool {
    x is Opened || x is Refused || x is Tls
}

/// `xs` are acts that a step's entries are: of `h[at]` alone.
pub open spec fn rx_acts(xs: Seq<Act>, at: int) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> is_rx(#[trigger] xs[i]) && (xs[i] matches Act::Opened { at: b, .. } ==> b == at) && (xs[i] matches
        Act::Refused { at: b, .. } ==> b == at)
}

/// The datagram `h[at]` was received, act `i` of `a` is of it, and so is every packet since the datagram was taken up.
pub open spec fn since_ok(h: Seq<Ev>, a: Seq<Act>, i: int, at: int, seen: nat) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv
    &&& seen <= i
    &&& forall|k: int| seen <= k < i ==> ((#[trigger] a[k]) matches Act::Opened { at: b, .. } ==> b == at)
}

/// The datagrams and draws the acts name are in the history.
#[verifier::opaque]
pub open spec fn acts_in(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> match #[trigger] a[i] {
        Act::Opened { at, seen, .. } => since_ok(h, a, i, at, seen),
        Act::Refused { at, seen, code, .. } => since_ok(h, a, i, at, seen) && code != KEY_UPDATE_ERROR,
        Act::Tls { rand, .. } => 0 <= rand < h.len() && h[rand] is Rand,
        _ => true,
    }
}

/// Life `l` received what the connection with the log `log` did.
#[verifier::opaque]
pub open spec fn told_by(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, log: Seq<TlsCall>) -> bool {
    &&& acts_ok(chains, l.tp, log)
    &&& l.odcid == odcid_of(log)
    &&& norm(raw(h, l.acts)) == norm(log)
    &&& acts_in(h, l.acts)
}

/// `taken_ok` less `taken_rest`.
pub open spec fn taken_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv
    &&& packet_at(ev_data(h[at]), off)
    &&& seen <= a.len()
    &&& forall|i: int| seen <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: b, .. } ==> b == at)
    &&& !discarded(h, cfg, l, a.take(seen as int), p.kind)
    &&& !was_opened(a, p.kind, p.pn)
    &&& p.kind is OneRtt ==> hs_complete(h, cfg, l, a) && {
        let d = ev_data(h[at]).skip(off as int);
        let ks = keys_of(h, cfg, l, a, p.kind, gen)->0;
        kp_bit(d, 1 + quic::cid::LOCAL_CID_LEN as nat, ks.rx.hp) == (gen % 2 == 1)
    }
}

/// What `taken_ok` asks that no log says: that the packet names a connection ID of ours (RFC 9000 §5.2), that an Initial came in a
/// datagram large enough and from the source the first did (§14.1, §7.2), and that the key generations rise with the packet
/// numbers (RFC 9001 §6.4). docs/areas/cl-received.md has what each needs.
pub open spec fn taken_rest(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int, gen: nat, p: SpecPlain) -> bool {
    &&& p.dcid == l.odcid || issued_id(h, l, p.dcid)
    &&& p.kind is Initial ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM && (a.len() > 0 ==> p.scid == first_scid(a))
    &&& p.kind is OneRtt ==> forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen: n, p: q, .. }
        ==> q.kind is OneRtt && n > gen ==> p.pn < q.pn)
}

/// `opened_ok` less `taken_rest`: the packet is one the datagram received holds, protected with this connection's keys of its kind
/// and generation while they were in use, taken once.
pub open spec fn opened_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain) -> bool {
    &&& taken_heard(h, cfg, l, a, at, off, gen, seen, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) matches Ok((Some(q), _))
        && q == p
}

/// `refused_ok` less `taken_rest`.
pub open spec fn refused_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain, code: u64) -> bool {
    &&& taken_heard(h, cfg, l, a, at, off, gen, seen, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) == Err::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((code, p))
}

/// With what is left, that is the master theorem's clause, and nothing else is missing from it.
pub proof fn lemma_heard_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain, code: u64)
    ensures
        opened_ok(h, cfg, l, a, at, off, gen, seen, p) == (opened_heard(h, cfg, l, a, at, off, gen, seen, p) && taken_rest(h, l, a, at, gen, p)),
        refused_ok(h, cfg, l, a, at, off, gen, seen, p, code) == (refused_heard(h, cfg, l, a, at, off, gen, seen, p, code) && taken_rest(
            h,
            l,
            a,
            at,
            gen,
            p,
        )),
{
}

/// Every packet and every call of TLS of life `l` is as the RFC allows after the acts before it, but for `taken_rest` and 1-RTT's
/// CRYPTO bytes (`tls_heard`).
#[verifier::opaque]
pub open spec fn acts_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> match #[trigger] l.acts[i] {
        Act::Opened { at, off, gen, seen, p } => opened_heard(h, cfg, l, l.acts.take(i), at, off, gen, seen, p),
        Act::Refused { at, off, gen, seen, p, code } => refused_heard(h, cfg, l, l.acts.take(i), at, off, gen, seen, p, code),
        Act::Tls { level, data, rand } => crate::fed::tls_heard(h, cfg, l, l.acts.take(i), level, data, rand),
        _ => true,
    }
}

/// A life the account says nothing more of than its first packet, and gives no transport parameters: `unheard_in` says which.
pub open spec fn unheard(l: Life) -> bool {
    l.tp.len() == 0
}

/// The log begins with a packet's entry.
pub open spec fn begun(log: Seq<TlsCall>) -> bool {
    log.len() > 1 && kept(log[1]) && !(log[1] is Fed)
}

/// Life `l` began in the step from `old` to `new`, whose new connection logged no packet of the datagram that opened it. That
/// `accept` never does so needs an ensures of quic's (docs/areas/cl-received.md).
pub open spec fn unheard_born(old: SpecServer, new: SpecServer, l: Life) -> bool {
    &&& born(l) == old.hist.len()
    &&& exists|c: quic::route::ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) && !begun(new.slots[c].q.log)
}

} // verus!

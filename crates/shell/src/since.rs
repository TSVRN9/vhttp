//! What the clauses about a datagram read of the acts before it (`master::all_opened`: at the turn's clock read) is what the life's connection had when
//! the datagram's unit came (`calm.rs`): the same keys, packets and TLS.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::opens_here::opens_under;
use crate::theorem::*;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::was_got;

verus! {

/// The acts `a` and `b` heard the same.
#[verifier::opaque]
pub open spec fn heard_alike(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>) -> bool {
    norm(raw(h, a)) == norm(raw(h, b))
}

#[verifier::spinoff_prover]
pub proof fn lemma_alike_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        heard_alike(h, a, b),
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, l, b),
        hs_complete(h, cfg, l, a) == hs_complete(h, cfg, l, b),
        forall|k: PacketKind, g: nat| #[trigger] keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, l, b, k, g),
{
    reveal(heard_alike);
    lemma_tls_raw(h, cfg, l, a);
    lemma_tls_raw(h, cfg, l, b);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), raw(h, b));
}

#[verifier::spinoff_prover]
pub proof fn lemma_alike_opened(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        heard_alike(h, a, b),
    ensures
        largest_opened(a, k) == largest_opened(b, k),
        forall|pn: u64| #[trigger] was_opened(a, k, pn) == was_opened(b, k, pn),
{
    reveal(heard_alike);
    let (x, y) = (raw(h, a), raw(h, b));
    lemma_got_same(x, y, k);
    lemma_largest_raw(h, a, k);
    lemma_largest_raw(h, b, k);
    assert forall|pn: u64| #[trigger] was_opened(a, k, pn) == was_opened(b, k, pn) by {
        lemma_opened_raw(h, a, k, pn);
        lemma_opened_raw(h, b, k, pn);
        assert(was_got(x, k, pn) == was_got(y, k, pn));
    }
}

proof fn lemma_gone_by_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        discarded(h, cfg, l, a, PacketKind::Initial),
        forall|pn: u64| #[trigger] was_opened(a, PacketKind::Handshake, pn) == was_opened(b, PacketKind::Handshake, pn),
    ensures
        discarded(h, cfg, l, b, PacketKind::Initial),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
    assert(was_opened(a, PacketKind::Handshake, a[i]->Opened_p.pn));
}

#[verifier::spinoff_prover]
pub proof fn lemma_alike_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        heard_alike(h, a, b),
    ensures
        discarded(h, cfg, l, a, k) == discarded(h, cfg, l, b, k),
{
    lemma_alike_tls(h, cfg, l, a, b);
    lemma_alike_opened(h, a, b, PacketKind::Handshake);
    if k is Initial {
        if discarded(h, cfg, l, a, k) {
            lemma_gone_by_opened(h, cfg, l, a, b);
        }
        if discarded(h, cfg, l, b, k) {
            lemma_gone_by_opened(h, cfg, l, b, a);
        }
    }
}

/// A packet opens after the ones as after the others.
#[verifier::spinoff_prover]
pub proof fn lemma_alike_opens(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        heard_alike(h, a, b),
        opens_under(h, cfg, l, a, d, off, g, p, bad),
    ensures
        opens_under(h, cfg, l, b, d, off, g, p, bad),
{
    hide(keys_of);
    lemma_alike_tls(h, cfg, l, a, b);
    lemma_alike_opened(h, a, b, p.kind);
    lemma_alike_gone(h, cfg, l, a, b, p.kind);
    reveal(opens_under);
    assert(keys_of(h, cfg, l, a, p.kind, g) == keys_of(h, cfg, l, b, p.kind, g));
}

} // verus!

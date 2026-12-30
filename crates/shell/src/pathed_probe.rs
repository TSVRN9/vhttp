//! What `pathed.rs` puts in owes no probe and pays none: `Act::Path` is nothing to `unprobed` and `owes_probe` (`lemma_pathed_owes`,
//! `lemma_pathed_probes`), so what `probe_at.rs` and `home_probe.rs` have of the woven acts of an open connection they have of its whole ones,
//! wherever its client went.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::lives::*;
use crate::master::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::pathed::{last_opened, lemma_last_opened, lemma_turned_last, on_road, pathed, road, turned};
use crate::probe_owed::*;
use crate::probed::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::woven::{strayed, strays};
use quic::route::ConnId;
use quic::api_spec::ld_run::LdState;
use quic::payload::PacketKind;
use tls::server::spec_on_crypto;

verus! {

/// `b` says of the packets, and of TLS, what `a` does.
pub open spec fn alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& pkts(h, b) == pkts(h, a)
    &&& tls(h, cfg, l, b) == tls(h, cfg, l, a)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) == is_lost(a, k, pn)
    &&& discarded(h, cfg, l, b, PacketKind::Initial) == discarded(h, cfg, l, a, PacketKind::Initial)
}

/// One act more, `x`, after `a`.
proof fn lemma_known_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a.push(x), k, pn) == (is_acked(a, k, pn) || (x matches Act::Acked { k: j, pn: n, .. } && j == k && n == pn)),
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(a.push(x), k, pn) == (is_lost(a, k, pn) || (x matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)),
        discarded(h, cfg, l, a.push(x), PacketKind::Initial) == (discarded(h, cfg, l, a, PacketKind::Initial) || (x matches Act::Opened { p, .. } && p.kind is Handshake)),
{
    let b = a.push(x);
    let n = a.len() as int;
    assert(b[n] == x);
    assert(forall|i: int| 0 <= i < n ==> b[i] == a[i]);
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == (is_acked(a, k, pn) || (x matches Act::Acked { k: j, pn: m, .. } && j == k && m == pn)) by {
        if is_acked(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: m, .. } && k2 == k && m == pn);
            assert(b[i] == a[i]);
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) == (is_lost(a, k, pn) || (x matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
        if is_lost(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: m, .. } && k2 == k && m == pn);
            assert(b[i] == a[i]);
        }
    }
    if discarded(h, cfg, l, a, PacketKind::Initial) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        assert(b[i] == a[i]);
    }
}

/// The two folds: what was sent, and TLS.
#[verifier::spinoff_prover]
proof fn lemma_turned_folds(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        pkts(h, turned(a, i, to)) == pkts(h, a),
        tls(h, cfg, l, turned(a, i, to)) == tls(h, cfg, l, a),
    decreases a.len(),
{
    hide(spec_on_crypto);
    hide(turned);
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(a.push(Act::Path { to }).drop_last() =~= a);
        assert(pkts(h, a.push(Act::Path { to })) =~= pkts(h, a));
    } else {
        let c = turned(a.drop_last(), i, to);
        lemma_turned_folds(h, cfg, l, a.drop_last(), i, to);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        alike(h, cfg, l, a, turned(a, i, to)),
    decreases a.len(),
{
    hide(tls);
    hide(pkts);
    hide(is_acked);
    hide(is_lost);
    hide(discarded);
    hide(turned);
    lemma_turned_last(a, i, to);
    lemma_turned_folds(h, cfg, l, a, i, to);
    if i == a.len() {
        lemma_known_more(h, cfg, l, a, Act::Path { to });
    } else {
        let (b, x) = (a.drop_last(), a.last());
        let c = turned(b, i, to);
        lemma_turned_alike(h, cfg, l, b, i, to);
        lemma_known_more(h, cfg, l, b, x);
        lemma_known_more(h, cfg, l, c, x);
        assert(b.push(x) =~= a);
    }
}

proof fn lemma_alike_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(h, cfg, l, a, b),
    ensures
        in_wait(h, cfg, l, b, k) == in_wait(h, cfg, l, a, k),
{
    assert(discarded(h, cfg, l, b, k) == discarded(h, cfg, l, a, k));
    assert forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k implies outstanding(h, cfg, l, b, pkts(h, a)[i]) == outstanding(
        h,
        cfg,
        l,
        a,
        pkts(h, a)[i],
    ) by {}
}

#[verifier::spinoff_prover]
proof fn lemma_turned_unprobed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr, k: PacketKind)
    requires
        0 <= i <= a.len(),
    ensures
        unprobed(h, cfg, l, turned(a, i, to), k) == unprobed(h, cfg, l, a, k),
        owes_probe(turned(a, i, to), k) == owes_probe(a, k),
    decreases a.len(),
{
    hide(in_wait);
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(a.push(Act::Path { to }).drop_last() =~= a);
    } else {
        let c = turned(a.drop_last(), i, to);
        lemma_turned_unprobed(h, cfg, l, a.drop_last(), i, to, k);
        lemma_turned_alike(h, cfg, l, a.drop_last(), i, to);
        lemma_alike_waits(h, cfg, l, a.drop_last(), c, k);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

/// The probes that recovery owes, the acts do.
pub proof fn lemma_pathed_owes(g: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, from: Addr, to: Addr, s: LdState)
    requires
        0 <= n,
        owes_told(h, cfg, l, a, s),
    ensures
        owes_told(h, cfg, l, pathed(g, a, n, from, to), s),
{
    reveal(pathed);
    reveal(owes_told);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        assert forall|k: PacketKind| quic::api_spec::ld_owed::probe_due(s, k) implies #[trigger] unprobed(h, cfg, l, turned(a, i, to), k) by {
            lemma_turned_unprobed(h, cfg, l, a, i, to, k);
            assert(unprobed(h, cfg, l, a, k));
        }
    }
}

/// The path act of a timer (`woven::strayed`) changes neither.
pub proof fn lemma_strayed_owes(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>, s: LdState)
    requires
        owes_told(h, cfg, l, g, s),
    ensures
        owes_told(h, cfg, l, strayed(old, u, new, c, g), s),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let (i, to) = (g.len() as int, road(new, c));
        lemma_turned_last(g, i, to);
        reveal(owes_told);
        assert forall|k: PacketKind| quic::api_spec::ld_owed::probe_due(s, k) implies #[trigger] unprobed(h, cfg, l, turned(g, i, to), k) by {
            lemma_turned_unprobed(h, cfg, l, g, i, to, k);
            assert(unprobed(h, cfg, l, g, k));
        }
    }
}

pub proof fn lemma_strayed_probes(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>, s: LdState)
    requires
        probes_told(g, s),
    ensures
        probes_told(strayed(old, u, new, c, g), s),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let (i, to) = (g.len() as int, road(new, c));
        lemma_turned_last(g, i, to);
        assert forall|k: PacketKind| #[trigger] owes_probe(turned(g, i, to), k) implies quic::api_spec::ld_gone::given_up(s, k)
            || s.v.probes_owed[quic::api::recovery::sp(k)] > 0 by {
            lemma_turned_unprobed(h, arbitrary(), arbitrary(), g, i, to, k);
        }
    }
}

/// ... and those that the acts owe, recovery does.
pub proof fn lemma_pathed_probes(g: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, s: LdState)
    requires
        0 <= n,
        probes_told(a, s),
    ensures
        probes_told(pathed(g, a, n, from, to), s),
{
    reveal(pathed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        assert forall|k: PacketKind| #[trigger] owes_probe(turned(a, i, to), k) implies quic::api_spec::ld_gone::given_up(s, k)
            || s.v.probes_owed[quic::api::recovery::sp(k)] > 0 by {
            lemma_turned_unprobed(g, arbitrary(), arbitrary(), a, i, to, k);
        }
    }
}

} // verus!

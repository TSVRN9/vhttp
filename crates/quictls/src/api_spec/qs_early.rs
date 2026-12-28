//! A packet is taken while its space is in use, whatever came before it in its own datagram (`lemma_got_live`), and so is one refused (`lemma_bad_live`; RFC 9001 §4.9.1, §4.9.2):
//! `may_take` says it of the log when the datagram was taken up.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_link::*;
use super::qs_taken::*;
use super::qs_tls::*;
use super::qs_view::*;
use crate::glue::*;
use quic::aead::SpecKeyPair;
use quic::payload::PacketKind;
use tls::server::*;

verus! {

/// Packets do not move TLS.
proof fn lemma_fold_idle(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, n: int)
    requires
        0 <= n <= a.len(),
        forall|i: int| n <= i < a.len() ==> (#[trigger] a[i]) is Got,
    ensures
        tls_fold(cfg, tp, a) == tls_fold(cfg, tp, a.take(n)),
    decreases a.len(),
{
    hide(spec_on_crypto);
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        assert forall|i: int| n <= i < b.len() implies (#[trigger] b[i]) is Got by {
            assert(a[i] == b[i]);
        }
        lemma_fold_idle(cfg, tp, b, n);
        assert(b.take(n) =~= a.take(n));
        assert(a[a.len() - 1] is Got);
    }
}

/// Entry `i`, a packet, is among those taken, and those of the entries before it come before.
proof fn lemma_got_place(a: Seq<TlsCall>, i: int) -> (n: int)
    requires
        0 <= i < a.len(),
        a[i] is Got,
    ensures
        n == got_pkts(a.take(i)).len(),
        0 <= n < got_pkts(a).len(),
        got_pkts(a)[n] == a[i]->Got_p,
        got_pkts(a).take(n) == got_pkts(a.take(i)),
    decreases a.len(),
{
    let b = a.drop_last();
    lemma_got_push(b, a.last());
    assert(b.push(a.last()) =~= a);
    if i == a.len() - 1 {
        assert(a.take(i) =~= b);
        assert(got_pkts(a).take(got_pkts(b).len() as int) =~= got_pkts(b));
        got_pkts(b).len() as int
    } else {
        let n = lemma_got_place(b, i);
        assert(b.take(i) =~= a.take(i));
        assert(got_pkts(a).take(n) =~= got_pkts(b).take(n));
        n
    }
}

/// The packet of entry `m`, taken or refused, is of a space not discarded by the entries before it.
#[verifier::spinoff_prover]
pub proof fn lemma_got_live(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, m: int)
    requires
        acts_ok(cfg, tp, log),
        log[m] is Got ==> initials_early(got_pkts(log)),
        0 <= m < log.len(),
        log[m] is Got || log[m] is Bad,
    ensures
        log[m] matches TlsCall::Got { p, .. } ==> !gone(cfg, tp, log.take(m), p.kind),
        log[m] matches TlsCall::Bad { p, .. } ==> !gone(cfg, tp, log.take(m), p.kind),
{
    hide(spec_on_crypto);
    let a = log.take(m);
    let (d, seen, p) = match log[m] {
        TlsCall::Bad { d, seen, p, .. } => (d, seen, p),
        _ => (log[m]->Got_d, log[m]->Got_seen, log[m]->Got_p),
    };
    assert(may_follow(cfg, tp, a, log[m])) by {
        reveal(acts_ok);
    }
    // a refused Initial packet says it of itself (`bad_ok`)
    if log[m] is Bad && p.kind is Initial {
        reveal(bad_ok);
        return;
    }
    let (off, gen) = match log[m] {
        TlsCall::Bad { off, gen, .. } => (off, gen),
        _ => (log[m]->Got_off, log[m]->Got_gen),
    };
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key);
    assert(may_take(cfg, tp, a, d, off, gen, seen, p, key)) by {
        if log[m] is Bad {
            reveal(bad_ok);
        } else {
            reveal(got_ok);
        }
    }
    reveal(may_take);
    match p.kind {
        PacketKind::Initial => {
            if exists|pn: u64| was_got(a, PacketKind::Handshake, pn) {
                let pn = choose|pn: u64| was_got(a, PacketKind::Handshake, pn);
                reveal(was_got);
                let i = choose|i: int| 0 <= i < a.len() && got_is(#[trigger] a[i], PacketKind::Handshake, pn);
                let (u, n) = (lemma_got_place(a, i), lemma_got_place(log, m));
                assert(got_pkts(log).take(n)[u] == got_pkts(log)[u]);
                reveal(initials_early);
            }
        },
        PacketKind::Handshake => {
            assert forall|i: int| seen <= i < a.len() implies (#[trigger] a[i]) is Got by {
                assert(got_from(a[i], d));
            }
            lemma_fold_idle(cfg, tp, a, seen as int);
        },
        PacketKind::OneRtt => {},
    }
}

/// So is that of a packet refused.
#[verifier::spinoff_prover]
pub proof fn lemma_bad_live(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, m: int)
    requires
        acts_ok(cfg, tp, log),
        refused_early(log),
        0 <= m < log.len(),
        log[m] is Bad,
    ensures
        !gone(cfg, tp, log.take(m), log[m]->Bad_p.kind),
{
    hide(spec_on_crypto);
    let a = log.take(m);
    let (d, off, gen, seen, code, p) = (log[m]->Bad_d, log[m]->Bad_off, log[m]->Bad_gen, log[m]->Bad_seen, log[m]->Bad_code, log[m]->Bad_p);
    assert(may_follow(cfg, tp, a, log[m])) by {
        reveal(acts_ok);
    }
    reveal(bad_ok);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && is_bad(removed(a, d, off, seen, p.kind, key), gen, code, p);
    reveal(may_take);
    if p.kind is Handshake {
        assert forall|i: int| seen <= i < a.len() implies (#[trigger] a[i]) is Got by {
            assert(got_from(a[i], d));
        }
        lemma_fold_idle(cfg, tp, a, seen as int);
    }
}

} // verus!

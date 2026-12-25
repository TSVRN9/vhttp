//! What C3 (`master::crypto_said`) and C1 (`crypto_given`) are held to: a CRYPTO frame of bytes that TLS did not write at its level, or at another offset, or
//! before TLS did, is refused; and a life that is `life_ok` has it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
use quic::frame::SpecFrame;

verus! {

/// A life that is `life_ok` has `crypto_said`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_spoken(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        crypto_said(h, cfg, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies speaks_tls(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        let a = l.acts.take(i);
        assert(act_ok(h, cfg, l, a, l.acts[i]));
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies crypto_piece(
                tls(h, cfg, l, a).1, ps[x].kind, #[trigger] ps[x].frames[y]) by {
                assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, x), x));
                let _ = ps[x].frames[y];
            }
        }
    }
}

/// And `crypto_given`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_given(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        crypto_given(h, cfg, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies gives_tls(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
    }
}

/// TLS was given, at any level, bytes that are not the next of the client's stream there: some were left out, or given twice.
pub proof fn lemma_ungiven_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Tls { level, data, .. } && ({
            let a = ls[j].acts.take(i);
            let b = in_order_of(crypto_chunks(frames_in(h, a), kind_at(level)));
            let n = tls_fed(a, level);
            n + data.len() > b.len() || data != b.subrange(n as int, (n + data.len()) as int)
        }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!gives_tls(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]));
    assert(!crypto_given(h, cfg, ls[j]));
}

/// CRYPTO bytes TLS had not answered with by then, there.
pub proof fn lemma_unspoken_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, x: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        0 <= x < ls[j].acts[i]->Sent_ps.len(),
        0 <= y < ls[j].acts[i]->Sent_ps[x].frames.len(),
        ls[j].acts[i]->Sent_ps[x].frames[y] matches SpecFrame::Crypto { offset, data } && !is_piece(
            data, tls_messages(tls(h, cfg, ls[j], ls[j].acts.take(i)).1, level_of(ls[j].acts[i]->Sent_ps[x].kind)), offset),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(i);
    assert(!crypto_piece(tls(h, cfg, ls[j], a).1, ls[j].acts[i]->Sent_ps[x].kind, ls[j].acts[i]->Sent_ps[x].frames[y]));
    assert(!speaks_tls(h, cfg, ls[j], a, ls[j].acts[i]));
    assert(!crypto_said(h, cfg, ls[j]));
}

} // verus!

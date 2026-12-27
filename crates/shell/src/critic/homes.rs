//! `master::stays_home` is what `sent_allowed` asks of a datagram's local address, read over the whole life. A life that answers from
//! another address of the server's than it began at is refused (RFC 9000 §9, §18.2; docs/rca/2026-12-27-answers-from-a-new-address.md), and
//!a server that passes such a datagram of the client's over is not (`ends::lemma_move_ignored_rejects` asks for the rest).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_act_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        a.len() > 0 && at_home(h, a, ev_peer(h[at])),
{
}

/// A life that is `life_ok` stays at home.
pub proof fn lemma_life_home(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        stays_home(h, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> at_home(h, l.acts, ev_peer(h[at]))) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
            lemma_act_home(h, cfg, l, l.acts.take(i), at, ps, gens);
            assert(l.acts.take(i)[0] == l.acts[0]);
        }
    }
}

/// The defect: a client's datagram came to a second address of the server's, `x`, and the connection answers from there.
pub proof fn lemma_new_address_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[0] is Opened && ls[j].acts[i] is Sent,
        ev_peer(h[ls[j].acts[i]->Sent_at]) == x,
        x.local != ev_peer(h[ls[j].acts[0]->Opened_at]).local,
    ensures
        !accounts_proved(h, cfg, ls),
        !act_ok(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]),
{
    assert(!stays_home(h, ls[j]));
    let a = ls[j].acts.take(i);
    if i > 0 && act_ok(h, cfg, ls[j], a, ls[j].acts[i]) {
        lemma_act_home(h, cfg, ls[j], a, ls[j].acts[i]->Sent_at, ls[j].acts[i]->Sent_ps, ls[j].acts[i]->Sent_gens);
        assert(a[0] == ls[j].acts[0]);
    }
}

} // verus!

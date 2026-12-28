//! `master::amp_kept` is what `sent_allowed` asks of a datagram's size, read over the whole life: a life that is `life_ok` has it. A
//! datagram past three times what came for the connection from an address not validated is refused, and so is any answer to an address
//! from which nothing came for it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_act_amp(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        amp_ok(h, cfg, l, a, at),
{
}

/// A life that is `life_ok` keeps the limit.
pub proof fn lemma_life_amp(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        amp_kept(h, cfg, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> amp_ok(h, cfg, l, l.acts.take(i), at)) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
            lemma_act_amp(h, cfg, l, l.acts.take(i), at, ps, gens);
        }
    }
}

/// One datagram too long.
pub proof fn lemma_amplified_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, .. } && !validated(h, ls[j].acts.take(i), ev_peer(h[at])) && bytes_to(
            h,
            ls[j].acts.take(i),
            ev_peer(h[at]),
        ) + ev_data(h[at]).len() > 3 * bytes_for(h, ls[j], at as nat, ev_peer(h[at])) && !token_from(h, cfg, ls[j], ev_peer(h[at])),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!amp_kept(h, cfg, ls[j]));
}

/// Nothing came for the connection from `to`, whatever came from there for others.
proof fn lemma_none_for(h: Seq<Ev>, l: Life, n: nat, to: Addr)
    requires
        forall|b: int| 0 <= b < n && #[trigger] h[b] is Recv && ev_peer(h[b]) == to ==> !came_for(h, l, b),
    ensures
        bytes_for(h, l, n, to) == 0,
    decreases n,
{
    if n > 0 {
        lemma_none_for(h, l, (n - 1) as nat, to);
        if n <= h.len() {
            assert(h[n - 1] is Recv ==> ev_peer(h[n - 1]) == h[n - 1]->Recv_from);
        }
    }
}

/// A datagram to an address not validated that sent the connection nothing: what it sent to other connections buys no answer of this one.
pub proof fn lemma_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, .. } && at >= 0 && ev_data(h[at]).len() > 0 && !validated(h, ls[j].acts.take(i), ev_peer(h[at])) && !token_from(h, cfg, ls[j], ev_peer(h[at])) && forall|
            b: int,
        | 0 <= b < at && #[trigger] h[b] is Recv && ev_peer(h[b]) == ev_peer(h[at]) ==> !came_for(h, ls[j], b),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let at = ls[j].acts[i]->Sent_at;
    lemma_none_for(h, ls[j], at as nat, ev_peer(h[at]));
    lemma_amplified_rejects(h, cfg, ls, j, i);
}

} // verus!

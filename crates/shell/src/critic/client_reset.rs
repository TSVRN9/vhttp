//! `client_reset::acts_reset`, the clause of `accounts_proved` for the client's Stateless Resets (RFC 9000 §10.3.1): `life_ok` asks no
//! less, and `accounts_proved` refuses a history in which a connection ended for a datagram that was no reset of it, or two for one.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::*;
use crate::master::*;
use crate::theorem::*;

verus! {

/// Nor does it of one act.
#[verifier::spinoff_prover]
proof fn lemma_act_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        act_ok(h, cfg, l, a, Act::Reset { at }),
    ensures
        this_turns(h, a, at) && reset_ok(h, a, at),
{
}

/// The clause asks nothing `life_ok` does not.
#[verifier::spinoff_prover]
pub proof fn lemma_life_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        acts_reset(h, l),
{
    hide(act_ok);
    reveal(acts_reset);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Reset { at } ==> this_turns(h, l.acts.take(i), at)
        && reset_ok(h, l.acts.take(i), at)) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        if let Act::Reset { at } = l.acts[i] {
            lemma_act_reset(h, cfg, l, l.acts.take(i), at);
        }
    }
}

/// A connection that ended for a datagram that does not reset it, whatever the server says it took it for.
pub proof fn lemma_no_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Reset { at } && forall|to: Addr| !#[trigger] is_reset_to(h, ls[j].acts.take(i), ev_data(h[at]), to),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!acts_reset(h, ls[j])) by {
        reveal(acts_reset);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// The token of an ID that the connection had sent nothing to.
pub proof fn lemma_unused_id_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Reset,
        forall|n: int, c: Seq<u8>, to: Addr| 0 <= n < i ==> !#[trigger] sent_with(h, ls[j].acts[n], c, to),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(i);
    assert forall|to: Addr| !#[trigger] is_reset_to(h, a, ev_data(h[ls[j].acts[i]->Reset_at]), to) by {
        assert forall|n: int, c: Seq<u8>| 0 <= n < a.len() implies !#[trigger] sent_with(h, a[n], c, to) by {
            assert(a[n] == ls[j].acts[n]);
        }
    }
    lemma_no_reset_rejects(h, cfg, ls, j, i);
}

/// One datagram, two connections reset.
pub proof fn lemma_two_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, m: int, at: int)
    requires
        0 <= j < ls.len() && 0 <= k < ls.len() && j != k,
        0 <= i < ls[j].acts.len() && ls[j].acts[i] == (Act::Reset { at }),
        0 <= m < ls[k].acts.len() && ls[k].acts[m] == (Act::Reset { at }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(takes(ls[j].acts[i], at) && takes(ls[k].acts[m], at));
    assert(!owned_once(ls));
}

} // verus!

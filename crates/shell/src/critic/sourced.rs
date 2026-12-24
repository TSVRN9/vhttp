//! What C4 (`master::params_told`) is held to: parameters that are not the configuration's, or that name another source ID than a long
//! header sent carries, are refused; and a life that is `life_ok` has it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::tp_ids::params_plain;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;

verus! {

/// A life that is `life_ok` has `params_told`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_params(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        params_told(h, cfg, l),
{
    assert forall|i: int, k: int| #![trigger l.acts[i]->Sent_ps[k]]
        0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= k < l.acts[i]->Sent_ps.len() implies l.acts[i]->Sent_ps[k].kind is OneRtt || tp_ok(
        h, cfg, l, l.acts[i]->Sent_ps[k].scid) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert(packet_allowed(h, cfg, l, l.acts.take(i), ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, k), k));
        }
    }
}

/// A long header from another source ID than the parameters name, or a parameter (here `initial_max_data`) not the configuration's.
pub proof fn lemma_other_params_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int)
    requires
        params_plain(cfg),
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        0 <= k < ls[j].acts[i]->Sent_ps.len(),
        !(ls[j].acts[i]->Sent_ps[k].kind is OneRtt),
        rfc_transport_params(ls[j].tp, false) matches Ok(t) ==> t.initial_source_connection_id != Some(ls[j].acts[i]->Sent_ps[k].scid)
            || t.initial_max_data != cfg.params@.initial_max_data,
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!tp_ok(h, cfg, ls[j], ls[j].acts[i]->Sent_ps[k].scid));
    assert(!params_told(h, cfg, ls[j]));
}

} // verus!

//! How many of the client's connection IDs are active (docs/areas, mastercheck).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

pub open spec fn new_id(f: SpecFrame, n: u64) -> bool {
    f matches SpecFrame::NewConnectionId { seq, retire_prior_to, .. } && seq == n && retire_prior_to == 0
}

proof fn lemma_none_told(g: Seq<Fr>)
    requires
        g.len() == 2,
        new_id(g[0].f, 1),
        new_id(g[1].f, 2),
    ensures
        their_seqs(g) == set![0u64, 1, 2],
        set![0u64, 1, 2].len() == 3,
{
    reveal_with_fuel(seqs_issued, 3);
    assert(g.drop_last().last() == g[0]);
    assert(seqs_issued(g) =~= set![0u64, 1, 2]);
    assert(their_seqs(g) =~= set![0u64, 1, 2]);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# Connection IDs that are issued and not
//# retired are considered active;
/// MM-61, too strict: the client gave us its ID 1; we retired its ID 0 of our own accord, and it gave us ID 2 in its place, as
/// it SHOULD. Two are active and our limit is two, yet the statement counts three and has us close.
pub proof fn lemma_replacement_punished(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, x: Fr)
    requires
        cfg.params@.active_connection_id_limit == 2,
        g.len() == 1 && new_id(g[0].f, 1),
        new_id(x.f, 2),
        s.len() > 0 && s[0].f == SpecFrame::RetireConnectionId(0),
    ensures
        frame_broken(cfg, false, g, s, x, CONNECTION_ID_LIMIT_ERROR),
{
    lemma_none_told(g.push(x));
}

/// The finding of this file, for `account::lemma_account_findings`.
pub proof fn lemma_id_limit_findings(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, x: Fr)
{
    if cfg.params@.active_connection_id_limit == 2 && g.len() == 1 && new_id(g[0].f, 1) && new_id(x.f, 2) && s.len() > 0 && s[0].f
        == SpecFrame::RetireConnectionId(0) {
        lemma_replacement_punished(cfg, g, s, x);
    }
}

} // verus!

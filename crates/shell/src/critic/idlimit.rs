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

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# Connection IDs that are issued and not
//# retired are considered active;
/// MM-61 (fixed), which was too strict: the client gave us its ID 1; we retired its ID 0 of our own accord, and it gave us ID 2 in
/// its place, as it SHOULD. Two are active and our limit is two.
pub proof fn lemma_replacement_punished_rejects(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, x: Fr)
    requires
        cfg.params@.active_connection_id_limit == 2,
        g.len() == 1 && new_id(g[0].f, 1),
        new_id(x.f, 2),
        s.len() > 0 && s[0].f == SpecFrame::RetireConnectionId(0),
    ensures
        their_seqs(g.push(x), s).len() <= cfg.params@.active_connection_id_limit,
{
    let b = g.push(x);
    reveal_with_fuel(seqs_issued, 3);
    assert(b.drop_last() =~= g);
    assert(seqs_issued(b) =~= set![0u64, 1, 2]);
    assert(!their_seqs(b, s).contains(0));
    assert(their_seqs(b, s).subset_of(set![1u64, 2]));
    vstd::set_lib::lemma_len_subset(their_seqs(b, s), set![1u64, 2]);
}

} // verus!

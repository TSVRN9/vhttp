//! What `master::rests` refuses of what is sent until it is acknowledged (RFC 9000 §13.3): a server that waits with a byte of a stream, its end or a
//! RESET_STREAM in lost packets alone, or with a byte never sent that nothing holds back.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::{free, lemma_free_up};
#[cfg(verus_keep_ghost)]
use crate::critic::held::{lemma_byte_able, lemma_byte_due, new_due};
#[cfg(verus_keep_ghost)]
use crate::critic::rests::lemma_waited_owing_rejects;
#[cfg(verus_keep_ghost)]
use crate::critic::slept::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// No packet with stream data waits for the client, and what streams have bytes to send are in `u`, fewer than ten.
pub open spec fn grounded(h: Seq<Ev>, l: Life, a: Seq<Act>, u: Set<u64>) -> bool {
    &&& forall|j: u64| !#[trigger] airborne(h, a, j)
    &&& u.finite() && u.len() < quic::streams::BUFFERS
    &&& forall|j: u64| #[trigger] busy(h, l, a, j) ==> u.contains(j)
}

/// Then nothing is `held_up`.
#[verifier::spinoff_prover]
pub proof fn lemma_grounded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: Set<u64>, id: u64)
    requires
        grounded(h, l, a, u),
    ensures
        !held_up(h, cfg, l, a, id),
{
    reveal(held_up);
    assert forall|js: Seq<u64>| !#[trigger] ten_busy(h, l, a, js, id) by {
        if ten_busy(h, l, a, js, id) {
            js.unique_seq_to_set();
            assert(js.to_set().subset_of(u)) by {
                assert forall|j: u64| js.to_set().contains(j) implies u.contains(j) by {
                    let i = choose|i: int| 0 <= i < js.len() && js[i] == j;
                    assert(busy(h, l, a, js[i]));
                }
            }
            vstd::set_lib::lemma_len_subset(js.to_set(), u);
        }
    }
}

/// Nothing holds back a new byte of a stream none of whose bytes is on its way.
proof fn lemma_unkept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        forall|o: nat| !#[trigger] on_way(h, a, id, o),
    ensures
        !kept_back(h, cfg, l, a, id),
{
    reveal(kept_back);
}

/// A byte `n` of stream `id` never sent, which the client's credit lets go, with nothing in flight: a server that waits then is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unsent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64, n: nat, u: Set<u64>)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        new_due(h.take(at), cfg, l, l.acts.take(i), id, n),
        forall|o: nat| !#[trigger] on_way(h.take(at), l.acts.take(i), id, o),
        grounded(h.take(at), l, l.acts.take(i), u),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_grounded(g, cfg, l, a, u, id);
    lemma_unkept(g, cfg, l, a, id);
    lemma_byte_due(g, cfg, l, a, id, n, until);
    lemma_byte_able(g, cfg, l, a, id, n);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Stream(id, n));
}

/// Nor may one wait with byte `n` of a stream, or its end, sent and lost (`owes_stream`), whatever else is in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unresent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64, n: nat)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        new_due(h.take(at), cfg, l, l.acts.take(i), id, n),
        !is_new(h.take(at), l, l.acts.take(i), id, n),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_byte_due(g, cfg, l, a, id, n, until);
    lemma_byte_goes_again(g, cfg, l, a, id, n);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Stream(id, n));
}

#[verifier::spinoff_prover]
proof fn lemma_byte_goes_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat)
    requires
        free(h, cfg, l, a),
        has_credit(h, cfg, l, a, id, n),
        !is_new(h, l, a, id, n),
    ensures
        able(h, cfg, l, a, Duty::Stream(id, n)),
{
    reveal(free);
}

/// Nor with a RESET_STREAM it sent for a request whose every packet was lost.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_uncut_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        free(h.take(at), cfg, l, l.acts.take(i)),
        reset_by(frames_out(h.take(at), l.acts.take(i)), id),
        owes_reset(h.take(at), cfg, l, l.acts.take(i), id),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_cut_owed(g, cfg, l, a, until, id);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Reset(id));
}

#[verifier::spinoff_prover]
proof fn lemma_cut_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        owes_reset(h, cfg, l, a, id),
    ensures
        owes(h, cfg, l, a, until, Duty::Reset(id)),
{
    reveal(free);
    lemma_free_up(h, cfg, l, a);
}

} // verus!

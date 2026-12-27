//! What `master::rests` refuses of what is sent until it is acknowledged (RFC 9000 §13.3): a server that waits with a byte of a stream, its end or a
//! RESET_STREAM in lost packets alone, or with a byte never sent that nothing holds back.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::{free, lemma_free_up, owing};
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

/// No byte of a stream is on its way, and what streams have bytes to send, or data in flight, are in `u`, fewer than ten.
pub open spec fn grounded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: Set<u64>) -> bool {
    &&& forall|j: u64, o: nat| !#[trigger] on_way(h, a, j, o)
    &&& u.finite() && u.len() < quic::streams::BUFFERS
    &&& forall|j: u64| #[trigger] busy(h, cfg, l, a, j) ==> u.contains(j)
}

/// Then nothing is `held_up`.
#[verifier::spinoff_prover]
pub proof fn lemma_grounded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: Set<u64>, id: u64)
    requires
        grounded(h, cfg, l, a, u),
    ensures
        !held_up(h, cfg, l, a, id),
{
    reveal(held_up);
    lemma_unkept(h, cfg, l, a, id);
    assert forall|js: Seq<u64>| !#[trigger] ten_busy(h, cfg, l, a, js, id) by {
        if ten_busy(h, cfg, l, a, js, id) {
            js.unique_seq_to_set();
            assert(js.to_set().subset_of(u)) by {
                assert forall|j: u64| js.to_set().contains(j) implies u.contains(j) by {
                    let i = choose|i: int| 0 <= i < js.len() && js[i] == j;
                    assert(busy(h, cfg, l, a, js[i]));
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
        open_from(h, cfg, l, i),
        new_due(h.take(at), cfg, l, l.acts.take(i), id, n),
        grounded(h.take(at), cfg, l, l.acts.take(i), u),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_grounded(g, cfg, l, a, u, id);
    lemma_byte_due(g, cfg, l, a, id, n, until);
    lemma_byte_able(g, cfg, l, a, id, n);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Stream(id, n));
}

/// Nor may one wait with byte `n` of a stream, or its end, sent and lost (`owes_stream`), whatever else is in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unresent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64, n: nat)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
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

/// Nor with a RESET_STREAM it sent for a request whose every packet was lost, or one never sent that the client asked for,
/// a `cut_ground` calls for, or one read of that a GOAWAY of ours, sent, excluded (`turned_away`), when the client keeps no output of ours waiting.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_uncut_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        free(h.take(at), cfg, l, l.acts.take(i)),
        reset_by(frames_out(h.take(at), l.acts.take(i)), id) || stopped_by(frames_in(h.take(at), l.acts.take(i)), id) || cut_ground(h.take(at), cfg, l, l.acts.take(i), id)
            || turned_away(h.take(at), l, l.acts.take(i), id) && h3_read(l.acts.take(i), id).0 > 0 && !clogged(h.take(at), l, l.acts.take(i))
            && !all_busy(h.take(at), cfg, l, l.acts.take(i)),
        owes_reset(h.take(at), cfg, l, l.acts.take(i), id),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    assert(stream_reset_due(g, a, id) || !clogged(g, l, a) && !all_busy(g, cfg, l, a)) by { reveal(cut_ground); }
    lemma_cut_owed(g, cfg, l, a, until, id);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Reset(id));
}

#[verifier::spinoff_prover]
proof fn lemma_cut_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        owes_reset(h, cfg, l, a, id),
        stream_reset_due(h, a, id) || !clogged(h, l, a) && !all_busy(h, cfg, l, a),
    ensures
        owes(h, cfg, l, a, until, Duty::Reset(id)),
{
    crate::critic::debt::lemma_reset_owed(h, cfg, l, a, id, until);
    reveal(crate::critic::debt::owing);
}

/// Few streams have bytes to send, or data in flight: not `all_busy`.
#[verifier::spinoff_prover]
pub proof fn lemma_few_busy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: Set<u64>)
    requires
        grounded(h, cfg, l, a, u),
    ensures
        !all_busy(h, cfg, l, a),
{
    reveal(all_busy);
    assert forall|js: Seq<u64>, id: u64| !#[trigger] ten_busy(h, cfg, l, a, js, id) by {
        if ten_busy(h, cfg, l, a, js, id) {
            lemma_grounded(h, cfg, l, a, u, id);
            reveal(held_up);
        }
    }
}

/// Nor with a request read and no response written, when nothing the server sent before waits for the client.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unanswered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64, u: Set<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        free(h.take(at), cfg, l, l.acts.take(i)),
        grounded(h.take(at), cfg, l, l.acts.take(i), u),
        owing(h.take(at), cfg, l, l.acts.take(i), until, Duty::Reply(id)),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    reveal(free);
    lemma_few_busy(g, cfg, l, a, u);
    reveal(owing);
    assert(owes(g, cfg, l, a, until, Duty::Reply(id)));
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Reply(id));
}

/// The client's `n` request streams are used up and all but one of them, `x`, are over: more are owed.
#[verifier::spinoff_prover]
proof fn lemma_all_but_one(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64, x: int)
    requires
        params_ok(cfg),
        n == max_streams(kept_out(g, a), true, cfg.params@.initial_max_streams_bidi) && 0 < n < vstd::arithmetic::power2::pow2(60),
        opened_up_to(frames_in(g, a), (4 * (n - 1)) as u64),
        forall|k: int| 0 <= k < n && k != x ==> #[trigger] stream_over(g, cfg, l, a, (4 * k) as u64),
    ensures
        owes_streams(g, cfg, l, a, n),
{
    hide(stream_over);
    let open = vstd::set_lib::set_int_range(0, n as int).filter(|k: int| !stream_over(g, cfg, l, a, (4 * k) as u64));
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(open.subset_of(set![x]));
    vstd::set_lib::lemma_len_subset(open, set![x]);
    assert(streams_open(g, cfg, l, a, n) == open.len());
}

#[verifier::spinoff_prover]
proof fn lemma_more_due(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64, u: Set<u64>)
    requires
        crate::critic::rests::may_do(g, cfg, l, a),
        grounded(g, cfg, l, a, u),
        params_ok(cfg),
        owes_streams(g, cfg, l, a, n),
    ensures
        crate::critic::debt::owing(g, cfg, l, a, until, Duty::Streams(n)),
        lifted(g, cfg, l, a, Duty::Streams(n)),
{
    hide(owes_streams);
    crate::critic::debt::lemma_free(g, cfg, l, a);
    crate::critic::debt::lemma_streams_owing(g, cfg, l, a, until, n);
    lemma_few_busy(g, cfg, l, a, u);
    lemma_more_lifted(g, cfg, l, a, n);
}

#[verifier::spinoff_prover]
proof fn lemma_more_lifted(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64)
    requires
        params_ok(cfg),
        !all_busy(g, cfg, l, a),
    ensures
        lifted(g, cfg, l, a, Duty::Streams(n)),
{
}

/// `lemma_waited_owing_rejects`, of a duty the critics have as `owing`.
#[verifier::spinoff_prover]
proof fn lemma_waited_due_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        lifted(h.take(at), cfg, l, l.acts.take(i), d),
        crate::critic::debt::owing(h.take(at), cfg, l, l.acts.take(i), until, d),
    ensures
        !rests(h, cfg, l),
{
    reveal(crate::critic::debt::owing);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, d);
}

/// Nor with the client's `n` request streams used up and all but one of them, `x`, over.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_streamless_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, n: u64, x: int, u: Set<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        crate::critic::rests::may_do(h.take(at), cfg, l, l.acts.take(i)),
        grounded(h.take(at), cfg, l, l.acts.take(i), u),
        params_ok(cfg),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& n == max_streams(kept_out(g, a), true, cfg.params@.initial_max_streams_bidi) && 0 < n < vstd::arithmetic::power2::pow2(60)
            &&& opened_up_to(frames_in(g, a), (4 * (n - 1)) as u64)
            &&& forall|k: int| 0 <= k < n && k != x ==> #[trigger] stream_over(g, cfg, l, a, (4 * k) as u64)
        }),
    ensures
        !rests(h, cfg, l),
{
    hide(open_from);
    hide(read_at);
    hide(lifted);
    hide(owes_streams);
    hide(stream_over);
    hide(opened_up_to);
    hide(max_streams);
    hide(crate::critic::rests::may_do);
    hide(grounded);
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_all_but_one(g, cfg, l, a, n, x);
    lemma_more_due(g, cfg, l, a, until, n, u);
    lemma_waited_due_rejects(h, cfg, l, at, i, until, Duty::Streams(n));
}

} // verus!

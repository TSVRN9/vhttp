//! What lets a server wait though it has something to send (`master::able`), and how far each excuse goes: the short pieces and the runs of
//! acknowledged bytes of a stream (MM-101), a full record of packets in flight and a path too small (MM-102), the window of the path a
//! challenge goes to (MM-176), and none of these for a probe timeout but the amplification limit (MM-149).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::{free, lemma_debt, lemma_free_go, lemma_free_up, lemma_owing, lemma_wake_debt, owing};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::N_DATA;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::ranges::{FLOOR, MAX_FLUSH};
#[cfg(verus_keep_ghost)]
use quic::send_stream::MAX_SEND_RANGES;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// MM-101 (fixed), which was too strict: four short pieces of stream `id` are behind a byte on its way, and the few new bytes there are, or
/// that the client's credit lets go, wait for an acknowledgement. The server owed each of them at once.
pub proof fn lemma_short_pieces_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, s: Seq<int>, o: nat, n: nat, until: Option<u64>)
    requires
        short_run(h, a, id, s, o),
        new_left(h, cfg, l, a, id) < FLOOR,
        is_new(h, l, a, id, n),
    ensures
        !owing(h, cfg, l, a, until, Duty::Stream(id, n)),
{
    hide(tls);
    reveal(owing);
    reveal(kept_back);
    reveal(held_up);
}

/// The same behind `MAX_SEND_RANGES` runs of bytes acknowledged out of order.
pub proof fn lemma_gaps_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, s: Seq<nat>, o: nat, n: nat, until: Option<u64>)
    requires
        gap_run(h, a, id, s, o),
        is_new(h, l, a, id, n),
    ensures
        !owing(h, cfg, l, a, until, Duty::Stream(id, n)),
{
    hide(tls);
    reveal(owing);
    reveal(kept_back);
    reveal(held_up);
}

/// What a stream's new byte `n` needs to be a debt.
pub open spec fn new_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat) -> bool {
    &&& free(h, cfg, l, a) && owes_stream(h, cfg, a, l, id, n) && has_credit(h, cfg, l, a, id, n)
}

#[verifier::spinoff_prover]
proof fn lemma_byte_goes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat)
    requires
        may_go(h, cfg, l, a),
        !spent(h, cfg, l, a),
        has_credit(h, cfg, l, a, id, n),
        !held_up(h, cfg, l, a, id),
    ensures
        able(h, cfg, l, a, Duty::Stream(id, n)),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_byte_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_stream(h, cfg, a, l, id, n),
    ensures
        debt(h, cfg, l, a, until, Duty::Stream(id, n)),
{
    hide(debt);
    hide(tls);
    lemma_free_up(h, cfg, l, a);
    crate::critic::debt::lemma_due_byte(h, cfg, l, a, id, n, until);
}

#[verifier::spinoff_prover]
pub proof fn lemma_byte_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat)
    requires
        free(h, cfg, l, a),
        has_credit(h, cfg, l, a, id, n),
        !held_up(h, cfg, l, a, id),
    ensures
        able(h, cfg, l, a, Duty::Stream(id, n)),
{
    hide(able);
    hide(tls);
    hide(may_go);
    hide(has_credit);
    lemma_free_go(h, cfg, l, a);
    assert(!spent(h, cfg, l, a)) by {
        reveal(free);
    }
    lemma_byte_goes(h, cfg, l, a, id, n);
}

/// A new byte that is not held back is a debt.
#[verifier::spinoff_prover]
pub proof fn lemma_new_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        !held_up(h, cfg, l, a, id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    // no `hide` here: with `debt` and `able` hidden this ran out at 12M, without it takes 2%
    lemma_byte_due(h, cfg, l, a, id, n, until);
    lemma_byte_able(h, cfg, l, a, id, n);
    lemma_owing(h, cfg, l, a, until, Duty::Stream(id, n));
    lemma_debt(h, cfg, l, a, until, Duty::Stream(id, n));
}

/// The reasons to wait beside those of MM-101 are not there: no whole queue of the stream is out, no other stream is behind its own short
/// pieces while the connection's credit has no full piece left, and ten others are not busy.
pub open spec fn rest_free(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    &&& forall|o: nat| !#[trigger] queue_out(h, a, id, o)
    &&& may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) - high_all(frames_out(h, a)) >= FLOOR || forall|j: u64| !#[trigger] stuck(h, l, a, j)
    &&& forall|js: Seq<u64>| !#[trigger] ten_busy(h, cfg, l, a, js, id)
}

pub proof fn lemma_not_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        !kept_back(h, cfg, l, a, id),
        rest_free(h, cfg, l, a, id),
        id == 3 ==> forall|s: Seq<int>, o: nat| !#[trigger] short_run(h, a, id, s, o),
    ensures
        !held_up(h, cfg, l, a, id),
{
    reveal(held_up);
}

/// The excuse of MM-101 goes no further, 1: nothing of the stream is on its way, so no acknowledgement and no loss will come to end the wait. A
/// server that sleeps on a new byte then is refused, however many short pieces it sent before.
pub proof fn lemma_none_in_flight_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        forall|o: nat| !#[trigger] on_way(h, a, id, o),
        may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) - high_all(frames_out(h, a)) >= FLOOR || forall|j: u64| !#[trigger] stuck(h, l, a, j),
        forall|js: Seq<u64>| !#[trigger] ten_busy(h, cfg, l, a, js, id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(kept_back);
    lemma_not_held(h, cfg, l, a, id);
    lemma_new_owed(h, cfg, l, a, id, n, until);
}

/// Nothing is in flight and no stream is out of the client's credit: however many streams have bytes written, eleven or a thousand, none of them
/// is a reason for another to wait, and a server that sleeps on one is refused.
pub proof fn lemma_unsent_answers_excuse_none_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        forall|j: u64| !#[trigger] airborne(h, a, j),
        forall|j: u64| !#[trigger] unfunded(h, cfg, l, a, j),
        forall|o: nat| !#[trigger] on_way(h, a, id, o),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert forall|js: Seq<u64>| !#[trigger] ten_busy(h, cfg, l, a, js, id) by {
        if ten_busy(h, cfg, l, a, js, id) {
            assert(busy(h, cfg, l, a, js[0]));
        }
    }
    assert(!unfunded(h, cfg, l, a, id));
    lemma_none_in_flight_rejects(h, cfg, l, a, id, n, until);
}

/// 2: `FLOOR` new bytes may go, which make no short piece, and the client left no gap in what it acknowledged.
pub proof fn lemma_long_piece_kept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        new_left(h, cfg, l, a, id) >= FLOOR,
        rest_free(h, cfg, l, a, id),
        id == 3 ==> forall|s: Seq<int>, o: nat| !#[trigger] short_run(h, a, id, s, o),
        forall|x: nat, y: nat| x < y && #[trigger] on_way(h, a, id, x) ==> !#[trigger] byte_reached(h, a, id, y),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(kept_back);
    assert forall|s: Seq<nat>, o: nat| !#[trigger] gap_run(h, a, id, s, o) by {
        if gap_run(h, a, id, s, o) {
            assert(o < s[0] && byte_reached(h, a, id, s[0]));
        }
    }
    lemma_not_held(h, cfg, l, a, id);
    lemma_new_owed(h, cfg, l, a, id, n, until);
}

/// The frames sent that are short pieces of stream `id`.
pub open spec fn shorts(h: Seq<Ev>, a: Seq<Act>, id: u64) -> Set<int> {
    vstd::set_lib::set_int_range(0, frames_out(h, a).len() as int).filter(|i: int| short_piece(frames_out(h, a)[i], id))
}

/// 3: fewer than `MAX_FLUSH` short pieces were ever sent on the stream, and no gap is in what was acknowledged.
pub proof fn lemma_few_pieces_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        shorts(h, a, id).len() < MAX_FLUSH,
        rest_free(h, cfg, l, a, id),
        forall|x: nat, y: nat| x < y && #[trigger] on_way(h, a, id, x) ==> !#[trigger] byte_reached(h, a, id, y),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(kept_back);
    let f = frames_out(h, a);
    let short = shorts(h, a, id);
    assert forall|s: Seq<int>, o: nat| !#[trigger] short_run(h, a, id, s, o) by {
        if short_run(h, a, id, s, o) {
            assert forall|i: int, j: int| 0 <= i < j < s.len() implies s[i] != s[j] by {
                assert(end_on(f[s[i]].f, id) <= f[s[j]].f->Stream_offset);
                assert(short_piece(f[s[j]], id));
            }
            assert(s.no_duplicates());
            s.unique_seq_to_set();
            vstd::set_lib::lemma_int_range(0, f.len() as int);
            assert(s.to_set().subset_of(short)) by {
                assert forall|x: int| #[trigger] s.to_set().contains(x) implies short.contains(x) by {
                    let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                    assert(0 <= s[i] < f.len());
                }
            }
            vstd::set_lib::lemma_len_subset(s.to_set(), short);
        }
    }
    assert forall|s: Seq<nat>, o: nat| !#[trigger] gap_run(h, a, id, s, o) by {
        if gap_run(h, a, id, s, o) {
            assert(o < s[0] && byte_reached(h, a, id, s[0]));
        }
    }
    lemma_not_held(h, cfg, l, a, id);
    lemma_new_owed(h, cfg, l, a, id, n, until);
}

/// MM-102 (fixed), which was too strict: `N_DATA` packets are in flight, all a server keeps a record of. What is no probe waits for one of them
/// to be acknowledged or lost.
#[verifier::spinoff_prover]
pub proof fn lemma_full_records_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        tracked(h, cfg, l, a) >= N_DATA,
        d is Stream || d is Crypto || d is Challenge || d is Reset || d is Retire || d is Stop || d is NewId || d is Data
            || d is StreamData || d is Streams,
    ensures
        !owing(h, cfg, l, a, until, d),
{
    hide(debt);
    reveal(owing);
}

/// Where an element of what a filter keeps came from.
proof fn lemma_filtered_from<A>(s: Seq<A>, p: spec_fn(A) -> bool, i: int) -> (j: int)
    requires
        0 <= i < s.filter(p).len(),
    ensures
        0 <= j < s.len() && s[j] == s.filter(p)[i],
    decreases s.len(),
{
    reveal(Seq::filter);
    if i < s.drop_last().filter(p).len() {
        lemma_filtered_from(s.drop_last(), p, i)
    } else {
        s.len() - 1
    }
}

/// The excuse goes no further: with fewer in flight, so with none, the record is not full.
pub proof fn lemma_empty_record_excuse_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).counts ==> !outstanding(h, cfg, l, a, pkts(h, a)[i]),
    ensures
        tracked(h, cfg, l, a) == 0,
{
    reveal(tracked);
    let p = |x: Pkt| x.counts && outstanding(h, cfg, l, a, x);
    let f = pkts(h, a).filter(p);
    if f.len() > 0 {
        pkts(h, a).lemma_filter_pred(p, 0);
        let j = lemma_filtered_from(pkts(h, a), p, 0);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// MM-102's other half (fixed), which was too strict: the path carries no 1200 bytes, and the server owed what it MUST NOT send there: data,
/// a probe, an acknowledgement.
#[verifier::spinoff_prover]
pub proof fn lemma_too_small_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty, k: PacketKind)
    requires
        too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        d is Stream || d is Crypto || d is Done || d is Reset || d is Retire || d is Stop || d is NewId || d is Data || d is StreamData || d is Streams
            || d is Probe,
    ensures
        !owing(h, cfg, l, a, until, d),
        !ack_room(h, cfg, l, a, k),
{
    hide(debt);
    reveal(owing);
    reveal(ack_room);
}

/// A close may go there, so it is owed.
pub proof fn lemma_too_small_close_kept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a),
        may_answer(h, cfg, l, a),
        !close_in(a, k) && keys_of(h, cfg, l, a, k, 0) is Some && !discarded(h, cfg, l, a, k),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_close_debt(h, cfg, l, a, until, k);
    lemma_debt(h, cfg, l, a, until, Duty::Close(k));
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// MM-176 (fixed), which was too strict: the window of the path the client left, or from which it probes, is full, and that of the path the connection
/// is on has room. The challenge or the answer to the first was owed, and MUST NOT go.
#[verifier::spinoff_prover]
pub proof fn lemma_other_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, y: Addr, n: int, x: Seq<u8>)
    requires
        flight_bytes(h, cfg, l, a, y) + MIN_INITIAL_DATAGRAM > cc(h, a, y).cwnd,
    ensures
        !owing(h, cfg, l, a, until, Duty::Challenge(y)),
        ev_peer(h[a[n]->Opened_at]) == y ==> !owing(h, cfg, l, a, until, Duty::Echo(n, x)),
{
    hide(debt);
    reveal(owing);
}

/// And it was too lax the other way about: the window of the path the connection is on is full, `y`'s is not, and the server sleeps on its
/// answer to a challenge from there.
#[verifier::spinoff_prover]
pub proof fn lemma_echo_behind_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int, x: Seq<u8>)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        !may_go(h, cfg, l, a),
        !spent(h, cfg, l, a),
        owes_echo(h, a, n, x),
        may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    hide(tls);
    reveal(owing);
    lemma_debt(h, cfg, l, a, until, Duty::Echo(n, x));
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// MM-149 (fixed): the address is not validated, the amplification limit has room, and the window is full. The server slept past its probe
/// timeout, though a probe needs no window (RFC 9002 §7): only the amplification limit sets that timer aside.
pub proof fn lemma_pto_behind_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, t: int)
    requires
        !ending(h, cfg, l, a),
        may_answer(h, cfg, l, a) && !may_go(h, cfg, l, a),
        pto_at(h, cfg, l, a, k) == Some(t),
        until matches Some(u) ==> u > t,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(due_at(h, cfg, l, a, t));
    lemma_wake_debt(h, cfg, l, a, until, t);
    lemma_debt(h, cfg, l, a, until, Duty::Wake(t));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# To avoid excessively small idle timeout periods, endpoints MUST
//# increase the idle timeout period to be at least three times the
//# current Probe Timeout (PTO).
/// A server waits until the idle end and no longer.
pub proof fn lemma_idle_overslept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, until: Option<u64>)
    requires
        !ending(h, cfg, l, a),
        idle_at(h, cfg, l, a, true) == Some(t),
        until matches Some(u) ==> u > t,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(due_at(h, cfg, l, a, t));
    lemma_wake_debt(h, cfg, l, a, until, t);
    lemma_debt(h, cfg, l, a, until, Duty::Wake(t));
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Sending multiple packets into the network without any delay between them creates a
//# packet burst that might cause short-term congestion and losses.
/// MM-177 (fixed), which was too strict: a probe timeout expired, and the two probes and what went after them came to the burst limit. The
/// probes did not count, so byte `o` of stream `id` was owed at once by a server whose limit was spent.
pub proof fn lemma_probes_in_burst_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, o: nat)
    requires
        burst_most(h, a) + 1200 > quic::api::recovery::BURST,
    ensures
        !owes(h, cfg, l, a, until, Duty::Stream(id, o)),
{
    lemma_burst_spent(h, cfg, l, a);
}

proof fn lemma_burst_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        burst_most(h, a) + 1200 > quic::api::recovery::BURST,
    ensures
        !may_go(h, cfg, l, a),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# Generating these errors is not mandatory, because
//# requiring that an endpoint generate these errors also means that the
//# endpoint needs to maintain the final size state for closed streams,
//# which could mean a significant state commitment.
/// MM-151 (fixed), which was too strict: the server read the end of stream `id`, and then bytes past it came. They were owed a reading at every wait
/// from then on, by a server that had forgotten the stream.
pub proof fn lemma_past_end_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: nat)
    requires
        h3_read(a, id).1,
    ensures
        !owing(h, cfg, l, a, until, Duty::Read(id, n)),
{
    reveal(owing);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# If the packet number for sending
//# reaches 2^62-1, the sender MUST close the connection without sending
//# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
//# a Stateless Reset (Section 10.3) in response to further packets that
//# it receives.
/// MM-178 (fixed), which was too strict: the connection has sent as many 1-RTT packets as there are packet numbers, or a key that has no update
/// sealed all it may. A probe, a stream's bytes, an answer to a challenge were still owed, and MUST NOT go. Nothing that sends is owed then;
#[verifier::spinoff_prover]
pub proof fn lemma_spent_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        spent(h, cfg, l, a),
        puts_out(d),
    ensures
        !owes(h, cfg, l, a, until, d),
{
    assert(!able(h, cfg, l, a, d)) by {
        lemma_spent_unable(h, cfg, l, a, d);
    }
    lemma_unable(h, cfg, l, a, until, d);
}

proof fn lemma_unable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        !able(h, cfg, l, a, d),
    ensures
        !owes(h, cfg, l, a, until, d),
{
}

#[verifier::spinoff_prover]
proof fn lemma_spent_unable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty)
    requires
        spent(h, cfg, l, a),
        puts_out(d),
    ensures
        !able(h, cfg, l, a, d),
{
    hide(spent);
}

/// but what was received is still to be used: a server that sleeps on a verdict is refused, spent or not.
pub proof fn lemma_spent_settles_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, i: int)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        0 <= i < pkts(h, a).len() && uncounted(h, cfg, l, a, pkts(h, a)[i]),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_settle_due(h, cfg, l, a, until, i);
    lemma_settle_able(h, cfg, l, a, i);
    lemma_owing(h, cfg, l, a, until, Duty::Settle(i));
    lemma_debt(h, cfg, l, a, until, Duty::Settle(i));
}

pub proof fn lemma_settle_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    ensures
        able(h, cfg, l, a, Duty::Settle(i)),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_settle_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, i: int)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        0 <= i < pkts(h, a).len() && uncounted(h, cfg, l, a, pkts(h, a)[i]),
    ensures
        debt(h, cfg, l, a, until, Duty::Settle(i)),
{
    hide(tls);
}

/// The excuse of `ten_busy` had for nothing, by the connection's credit (the old `unfunded`): with less than a full piece of it left every
/// stream with bytes never sent was "out of credit", so ten excused an eleventh with nothing on its way. Now: no byte is on its way, each
/// stream has credit for its next byte and the connection some, however little. A server that sleeps on a new byte then is refused, however
/// many streams wait to be sent.
pub proof fn lemma_starved_excuse_each_other_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        forall|j: u64| !#[trigger] airborne(h, a, j),
        forall|j: u64, o: nat| !#[trigger] on_way(h, a, j, o),
        forall|j: u64| may_send(tls(h, cfg, l, a).1, frames_in(h, a), j) > #[trigger] high(frames_out(h, a), j),
        may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) > high_all(frames_out(h, a)),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert forall|j: u64| !#[trigger] unfunded(h, cfg, l, a, j) by {
        lemma_credit_left(h, cfg, l, a, j);
    }
    lemma_unsent_answers_excuse_none_rejects(h, cfg, l, a, id, n, until);
}

/// Nothing is on its way, so no stream is behind its short pieces.
proof fn lemma_credit_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, j: u64)
    requires
        forall|i: u64, o: nat| !#[trigger] on_way(h, a, i, o),
        may_send(tls(h, cfg, l, a).1, frames_in(h, a), j) > high(frames_out(h, a), j),
        may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) > high_all(frames_out(h, a)),
    ensures
        !unfunded(h, cfg, l, a, j),
{
    hide(tls);
    assert forall|i: u64| !#[trigger] stuck(h, l, a, i) by {
        if stuck(h, l, a, i) {
            let (s, o) = choose|s: Seq<int>, o: nat| #[trigger] short_run(h, a, i, s, o);
            assert(on_way(h, a, i, o));
        }
    }
}

} // verus!

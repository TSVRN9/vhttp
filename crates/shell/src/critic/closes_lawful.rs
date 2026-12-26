//! Closes, a wait, an answer and new connection IDs that a lawful server may make and the statement refused (MM-167 to MM-170, MM-86, MM-91, MM-93), and the breach nearest to each, which it
//! still refuses.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::{integ_limit, ku_close_at};
use quic::codes::*;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// MM-167 (fixed), which was too strict: the server closed at a frame an RFC lets it close for, and a frame behind it in the same packet,
/// which it never processed, breaks a rule.
pub proof fn lemma_unread_violation_counts_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64)
    requires
        stopped_short(h, cfg, l, a, c) && may_close(h, cfg, l, a, false, c),
        closed_by_us(h, a) is None,
    ensures
        reason_ok(h, cfg, l, a, false, c),
{
}

/// The breach: act `k` had to end the connection, and the server took another packet, `m`, before it closed for something else.
#[verifier::spinoff_prover]
pub proof fn lemma_went_on_and_closed_milder_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, m: int, c: u64)
    requires
        act_ends(h, cfg, a, k) && k < m < a.len() && a[m] is Opened,
    ensures
        !stopped_short(h, cfg, l, a, c),
{
    reveal(stopped_short);
}

/// MM-168 (fixed), which was too strict: the client updated its keys twice, or used old keys after new ones, by a packet that was refused before its
/// frames were read, or the packet that began the generation was dropped (RFC 9001 §6.2, §6.4).
pub proof fn lemma_unread_update_unproved_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        update_early(h, cfg, l, a) || keys_crossed(h, cfg, l, a),
    ensures
        may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
{
    reveal(keys_misused);
}

/// MM-169 (fixed), which was too strict: of the packets that did not open some came to an ID the client had retired, which the server still knew.
pub proof fn lemma_retired_id_uncounted_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        packets_for(h, l, turn_end(h, a)) > integ_limit() + packets_opened(a),
    ensures
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// MM-169 (fixed): our keys are worn, and their first packet is acknowledged, but the client has sent none under its own of that generation.
pub proof fn lemma_update_not_answered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        sealed(a, PacketKind::OneRtt, gen_sent(a)) >= ku_close_at() && gen_got(a) < gen_sent(a),
    ensures
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

/// The breach: the client is under our newest keys and acknowledged them, so an update is possible, and the server closes instead.
pub proof fn lemma_update_was_possible_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        packets_for(h, l, turn_end(h, a)) <= integ_limit(),
        hs_complete(h, cfg, l, a) && gen_acked(h, a, gen_sent(a)) && gen_got(a) >= gen_sent(a),
    ensures
        !may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# To avoid excessively small idle timeout periods, endpoints MUST
//# increase the idle timeout period to be at least three times the
//# current Probe Timeout (PTO).
/// MM-170 (fixed), which was too strict: with a short idle timeout, a server had to wake three PTOs after the last activity though a probe timeout
/// had expired since, which doubles the current PTO (RFC 9002 §6.2.1). At the latest it wakes at three of those.
pub proof fn lemma_idle_without_backoff_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        idle_at(h, cfg, l, a, true) == Some(t),
        0 < cfg.params@.max_idle_timeout && cfg.params@.max_idle_timeout * 1000 < kept_for(h, cfg, l, a, true) * pow2(pto_count(h, cfg, l, a)),
    ensures
        t == last_active(h, a) + kept_for(h, cfg, l, a, true) * pow2(pto_count(h, cfg, l, a)),
{
}

/// MM-91 (fixed), which was too strict: the close with INVALID_TOKEN that RFC 9000 §8.1.2 says a server SHOULD send had no ground.
pub proof fn lemma_invalid_token_no_ground_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        token_in(h, cfg, born(l)) is Stale && !hs_complete(h, cfg, l, a),
    ensures
        may_close(h, cfg, l, a, false, INVALID_TOKEN),
{
}

/// The breach: the client's first datagram has no token of ours, or a good one.
pub proof fn lemma_token_blamed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !(token_in(h, cfg, born(l)) is Stale),
    ensures
        !may_close(h, cfg, l, a, false, INVALID_TOKEN),
{
}

/// MM-93 (fixed), which was too strict: the client came back with the token a Retry had given its address, and three times what it sent stayed the
/// limit until its first Handshake packet.
pub proof fn lemma_token_validates_nothing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        token_in(h, cfg, born(l)) is Valid && ev_peer(h[at]) == ev_peer(h[born(l)]),
    ensures
        amp_ok(h, cfg, l, a, at),
{
}

/// MM-86 (fixed), which was too strict: a server that has the client replace all its IDs at once was refused, for the ones to be retired counted.
/// Here ID `seq` has all before it retired.
pub proof fn lemma_retired_ids_count_rejects(h: Seq<Ev>, a: Seq<Act>, s: Seq<Fr>, seq: u64, limit: u64)
    requires
        forall|q: u64| #[trigger] seqs_issued(s).contains(q) ==> q < seq,
        limit > 0,
    ensures
        our_seqs(s, frames_in(h, a)).insert(seq).filter(|q: u64| q >= seq).len() <= limit,
{
    let x = our_seqs(s, frames_in(h, a)).insert(seq).filter(|q: u64| q >= seq);
    assert(x =~= set![seq]);
}

} // verus!

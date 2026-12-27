//! What limits each act of a `Life` (docs/areas, mastercheck): when a packet may be opened or refused.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, pow2};

verus! {

/// MM-3 (fixed): one packet that opens to an error is refused again and again, so that a server that must close and does not
/// has something to do for `moves` in every turn (RFC 9000 §11.1).
pub proof fn lemma_refused_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        a.last() is Refused,
        x is Refused,
    ensures
        !act_ok(h, cfg, l, a, x),
{
    let c = a.last()->Refused_code;
    assert(a[a.len() - 1] is Refused);
    assert(broken(h, cfg, l, a, false, c));
}

proof fn lemma_tick_le(h: Seq<Ev>, at: int)
    requires
        at >= 0,
    ensures
        tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_le(h, at - 1);
    }
}

/// `held_back` keeps only what came before the turn.
proof fn lemma_not_yet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        at >= t,
    ensures
        !held_back(h, cfg, l, a, at, p),
{
}

/// MM-14 (fixed): a packet is opened before it came, or after its turn, and a round trip is measured shorter than any was (RFC
/// 9002 §5.1).
pub proof fn lemma_opened_early_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        t < tick_of(h, at),
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    if at >= 0 {
        lemma_tick_le(h, at);
        lemma_not_yet(h, cfg, l, a, t, at, p);
    }
}

/// The datagram `h[at]` is of this turn, or its packet `p` was kept for it.
#[verifier::opaque]
spec fn in_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain) -> bool {
    this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)
}

/// What the last packet's ACK frames decided is done, or nothing more is asked of the connection.
#[verifier::opaque]
pub open spec fn may_go_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    settled(h, cfg, l, a) || ending(h, cfg, l, a)
}

proof fn lemma_opened_in_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0 && !(a.last() is Gone),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }) == (!left_stranded(h, a) && may_go_on(h, cfg, l, a) && in_time(h, cfg, l, a, at, p) && opened_ok(h, cfg, l, a, at, off, gen, seen, p)
            && !keys_gone(h, cfg, l, a, p.kind)),
{
    hide(opened_ok);
    reveal(in_time);
    reveal(may_go_on);
}

proof fn lemma_not_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    ensures
        a.len() > 0 && a.last() is Gone ==> !act_ok(h, cfg, l, a, x),
        last_tick(a) is Some ==> a.len() > 0,
{
}

proof fn lemma_kept_in_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        at < t,
        p.kind is OneRtt,
        !hs_complete(h, cfg, l, before_tick(a)),
    ensures
        in_time(h, cfg, l, a, at, p),
{
    reveal(in_time);
}

proof fn lemma_kept_not_in_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        tick_of(h, at) != t,
        hs_complete(h, cfg, l, before_tick(a)),
    ensures
        !in_time(h, cfg, l, a, at, p),
{
    reveal(in_time);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Received
//# packets protected with 1-RTT keys MAY be stored and later decrypted
//# and used once the handshake is complete.
/// MM-49 (fixed): such a packet, kept until the handshake completed in this turn, could not be opened then. Ours keeps one
/// datagram so (`stash_after`) and opens it in the pump that ends the handshake (`took_stash`).
pub proof fn lemma_kept_packet_lost_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        at < t,
        a.len() > 0 && !(a.last() is Gone),
        p.kind is OneRtt,
        !hs_complete(h, cfg, l, before_tick(a)),
        !left_stranded(h, a),
        may_go_on(h, cfg, l, a),
        opened_ok(h, cfg, l, a, at, off, gen, seen, p),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    lemma_kept_in_time(h, cfg, l, a, t, at, p);
    assert(!keys_gone(h, cfg, l, a, p.kind)) by { reveal(keys_gone); }
    lemma_opened_in_time(h, cfg, l, a, at, off, gen, seen, p);
}

/// It may be kept no longer: once a turn began with the handshake complete, only what that turn received is opened.
pub proof fn lemma_kept_too_long_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        tick_of(h, at) != t,
        hs_complete(h, cfg, l, before_tick(a)),
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    lemma_kept_not_in_time(h, cfg, l, a, t, at, p);
    lemma_not_gone(h, cfg, l, a, Act::Opened { at, off, gen, seen, p });
    if a.len() > 0 && !(a.last() is Gone) {
        lemma_opened_in_time(h, cfg, l, a, at, off, gen, seen, p);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
/// MM-195 (fixed): an Initial packet processed behind a Handshake packet of the same datagram: the keys were asked for as of the datagram's start.
/// So an attacker, who can make Initial packets, had a word still after the client's Handshake packet.
#[verifier::spinoff_prover]
pub proof fn lemma_initial_behind_handshake_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0 && !(a.last() is Gone),
        a.last() matches Act::Opened { at: b, p: q, .. } && b == at && q.kind is Handshake,
        p.kind is Initial,
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    assert(keys_gone(h, cfg, l, a, p.kind)) by { reveal(keys_gone); }
    lemma_opened_in_time(h, cfg, l, a, at, off, gen, seen, p);
}

/// The end of a life that a refused packet began: due at once, and over three PTOs later.
proof fn lemma_refused_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    requires
        a.len() == 1,
        a[0] is Refused,
    ensures
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a, long) == Some(time_of(h, a) + kept_for(h, cfg, l, a, long)),
{
    assert(broken(h, cfg, l, a, false, a[0]->Refused_code));
    assert(must_close(h, cfg, l, a));
    assert(end_at(h, cfg, l, a.drop_last(), long) is None);
}

/// The longest PTO of a life begun by a refused packet is that packet's address's.
#[verifier::spinoff_prover]
proof fn lemma_refused_ptos(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 1,
        a[0] is Refused,
    ensures
        kept_for(h, cfg, l, a, true) >= 3 * rtt_base(
            rtt(h, cfg, l, a, ev_peer(h[a[0]->Refused_at])),
            their_mad(tls(h, cfg, l, a).1),
            PacketKind::OneRtt,
        ),
{
    hide(rtt);
    hide(rtt_base);
    hide(tls);
    assert(longest_ptos(h, cfg, l, a, 0) == 0);
    assert(longest_ptos(h, cfg, l, a, 1) == longest_ptos(h, cfg, l, a, a.len()));
    lemma_backed_off(longest_ptos(h, cfg, l, a, 1), pto_count(h, cfg, l, a));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
/// MM-48 (fixed), which was too strict: the closing period of a life begun by a refused packet was due as it began, while
/// `gone_ok` kept it for three PTOs. It is due after three PTOs of that packet's address.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_birth_wakes_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 1,
        a[0] is Refused,
    ensures
        end_at(h, cfg, l, a, true) matches Some(t) && t >= time_of(h, a) + 3 * rtt_base(
            rtt(h, cfg, l, a, ev_peer(h[a[0]->Refused_at])),
            their_mad(tls(h, cfg, l, a).1),
            PacketKind::OneRtt,
        ),
{
    hide(ending);
    hide(end_at);
    hide(kept_for);
    hide(rtt);
    hide(tls);
    lemma_refused_end(h, cfg, l, a, true);
    lemma_refused_ptos(h, cfg, l, a);
}

/// No PTO expired.
pub proof fn lemma_no_backoff(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Pto),
    ensures
        pto_count(h, cfg, l, a) == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !((#[trigger] a.drop_last()[i]) is Pto) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_no_backoff(h, cfg, l, a.drop_last());
        assert(a[a.len() - 1] == a.last());
    }
}

/// A backoff only adds.
pub proof fn lemma_backed_off(p: int, n: nat)
    requires
        p >= 0,
    ensures
        p * pow2(n) >= p,
        pow2(0) == 1 && p * pow2(0) == p,
{
    lemma_pow2_pos(n);
    lemma2_to64();
    assert(p * pow2(n) >= p) by (nonlinear_arith)
        requires
            p >= 0,
            pow2(n) >= 1,
    ;
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When a PTO timer expires, the PTO backoff MUST be increased, resulting
//# in the PTO period being set to twice its current value.
/// MM-170, MM-180 (fixed), which was too strict: three times the current PTO is what an idle connection waits at least (RFC 9000 §10.1), and each PTO
/// that expired doubled that. A server that woke by then (`idle_end`), past three PTOs without their backoff, was told that it slept too
/// long. It is let, wherever the client is.
pub proof fn lemma_idle_without_backoff_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, t: int)
    requires
        0 <= i < a.len() && a[i] is Opened,
        ev_peer(h[a[i]->Opened_at]) == current_path(h, cfg, l, a),
        idle_end(h, cfg, l, a) == Some(t),
    ensures
        idle_at(h, cfg, l, a, true) matches Some(d) && t <= d,
{
    crate::critic::acks::lemma_waits_at_least_rejects(h, cfg, l, a, i, a.len());
    let (p, q, n) = (three_ptos(h, cfg, l, a), longest_ptos(h, cfg, l, a, a.len()), pto_count(h, cfg, l, a));
    assert(p * pow2(n) <= q * pow2(n)) by (nonlinear_arith)
        requires
            p <= q,
    ;
}

/// ... and by no more than that: the backoff counts once. A merge of two mends of the clause above multiplied by it twice, and a server that slept
/// on for as many times longer met the statement.
pub proof fn lemma_idle_backoff_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: int)
    requires
        0 < cfg.params@.max_idle_timeout,
        cfg.params@.max_idle_timeout * 1000 < longest_ptos(h, cfg, l, a, a.len()) * pow2(pto_count(h, cfg, l, a)),
        last_active(h, a) + longest_ptos(h, cfg, l, a, a.len()) * pow2(pto_count(h, cfg, l, a)) < until,
    ensures
        idle_at(h, cfg, l, a, true) matches Some(d) && d < until,
{
}

/// ... and the same of the closing and the draining period (RFC 9000 §10.2), of a connection whose PTO had expired when it ended.
pub proof fn lemma_end_without_backoff_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        0 <= i < a.len() && a[i] is Opened,
        ev_peer(h[a[i]->Opened_at]) == current_path(h, cfg, l, a),
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), true) is None,
    ensures
        end_at(h, cfg, l, a, true) matches Some(d) && time_of(h, a) + three_ptos(h, cfg, l, a) * pow2(pto_count(h, cfg, l, a)) <= d,
{
    crate::critic::acks::lemma_waits_at_least_rejects(h, cfg, l, a, i, a.len());
    let (p, q, n) = (three_ptos(h, cfg, l, a), longest_ptos(h, cfg, l, a, a.len()), pto_count(h, cfg, l, a));
    assert(p * pow2(n) <= q * pow2(n)) by (nonlinear_arith)
        requires
            p <= q,
    ;
    if a.last() is Opened {
        crate::critic::ended::lemma_upto_for(h, cfg, l, a, a.last()->Opened_p.frames.len());
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
//# Errors that result in the connection being unusable, such as an
//# obvious violation of protocol semantics or corruption of state that
//# affects an entire connection, MUST be signaled using a
//# CONNECTION_CLOSE frame (Section 19.19).
/// MM-65 (fixed): a life that a refused packet begins had no address (`current_path` was `arbitrary()`), so its close could go
/// there and to no client. Now it goes to where that packet came from, or at least to where a datagram of the connection's came from.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_birth_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() == 1,
        a[0] is Refused,
        ps.len() > 0 && ps[0].frames.len() > 0 && ps[0].frames[0] is ConnectionClose,
        ev_peer(h[at]) != ev_peer(h[a[0]->Refused_at]),
        ev_data(h[at]).len() > 0,
        !validated(h, a, ev_peer(h[at])) && !token_from(h, cfg, l, ev_peer(h[at])),
        bytes_for(h, l, at as nat, ev_peer(h[at])) == 0,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    crate::critic::master_rejects::lemma_amplification_rejects(h, cfg, l, a, at, ps, gens);
}

/// Packet `j` of the datagram that act `i` of an allowed life sends is allowed. Every critic that needs it takes it here: `act_ok` is dear to unfold.
#[verifier::spinoff_prover]
pub proof fn lemma_packet_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int, j: int)
    requires
        life_ok(h, cfg, l),
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Sent { ps, .. } && 0 <= j < ps.len(),
    ensures
        l.acts[i] matches Act::Sent { at, ps, gens } && packet_allowed(h, cfg, l, l.acts.take(i), ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j),
{
    if let Act::Sent { at, ps, gens } = l.acts[i] {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        lemma_sent_let(h, cfg, l, l.acts.take(i), at, ps, gens);
        lemma_packet_of(h, cfg, l, l.acts.take(i), at, ps, gens, j);
    }
}

proof fn lemma_sent_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        sent_allowed(h, cfg, l, a, at, ps, gens),
{
    hide(sent_allowed);
}

proof fn lemma_packet_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
        0 <= j < ps.len(),
    ensures
        packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j),
{
    hide(packet_allowed);
}

} // verus!

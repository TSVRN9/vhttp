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
use crate::critic::slept::{lemma_kept_past_deadline_rejects, read_at};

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
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }) == (may_go_on(h, cfg, l, a) && in_time(h, cfg, l, a, at, p) && opened_ok(h, cfg, l, a, at, off, gen, seen, p)
            && !keys_gone(h, cfg, l, a, p.kind)),
{
    hide(opened_ok);
    reveal(shuts);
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
    assert forall|s: int| !#[trigger] brought_close(h, cfg, l, a, s) by {
        if brought_close(h, cfg, l, a, s) {
            crate::closing_period::lemma_brought(h, cfg, l, a, s);
        }
    }
    crate::closing_period::lemma_closed_whole(h, cfg, l, a, long);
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# If a max_idle_timeout is specified by either endpoint in its
//# transport parameters (Section 18.2), the connection is silently
//# closed and its state is discarded when it remains idle for longer
//# than the minimum of the max_idle_timeout value advertised by both
//# endpoints.
/// docs/rca/2026-12-26-idle-timeout-that-never-comes.md: a server that adds the probes' backoff to the three PTOs sleeps past the end, and is refused, however many probes went
/// unanswered. (MM-170 and MM-180 had the backoff in this bound: the end then moved past each next probe, and a client that is gone was kept for ever.)
pub proof fn lemma_idle_with_backoff_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: int)
    requires
        0 < cfg.params@.max_idle_timeout,
        last_active(h, a) + cfg.params@.max_idle_timeout * 1000 < until,
        last_active(h, a) + longest_ptos(h, cfg, l, a, a.len()) < until,
    ensures
        idle_at(h, cfg, l, a, true) matches Some(d) && d < until,
{
}

/// Nor may it go sooner than three PTOs of the path it is on, if these are longer than the timeouts that were advertised (§10.1's MUST).
pub proof fn lemma_idle_too_soon_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        t < last_active(h, a) + three_ptos(h, cfg, l, a),
    ensures
        idle_at(h, cfg, l, a, false) matches Some(d) ==> t < d,
        idle_end(h, cfg, l, a) matches Some(d) ==> t < d,
{
}

/// What a server does while it hears nothing: it reads its clock, its probe timeouts expire, it sends, and it gives packets up for lost.
pub open spec fn unheard_act(x: Act) -> bool {
    x is Tick || x is Pto || x is Sent || x is Lost || x is Counted
}

proof fn lemma_unheard_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0 && unheard_act(a.last()),
    ensures
        rtt(h, cfg, l, a, x) == rtt(h, cfg, l, a.drop_last(), x),
{
}

proof fn lemma_unheard_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0 && unheard_act(a.last()),
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, l, a.drop_last()),
{
}

proof fn lemma_unheard_active(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0 && unheard_act(a.last()),
        eliciting_since(a.drop_last()),
    ensures
        last_active(h, a) == last_active(h, a.drop_last()),
        eliciting_since(a),
{
}

proof fn lemma_end_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, b) == x,
        rtt(h, cfg, l, a, x) == rtt(h, cfg, l, b, x),
        tls(h, cfg, l, a) == tls(h, cfg, l, b),
        last_active(h, a) == last_active(h, b),
    ensures
        idle_end(h, cfg, l, a) == idle_end(h, cfg, l, b),
{
    crate::gone_waited::lemma_three(h, cfg, l, a, x);
    crate::gone_waited::lemma_three(h, cfg, l, b, x);
}

/// A client that is gone, with a packet in flight that asked for an answer (`n` of the acts), and stays on one path: whatever probes go out to it from then on, the end
/// of the idle timeout is where it was. So one clock read past it is enough (`critic::slept::lemma_kept_past_deadline_rejects`).
pub proof fn lemma_silence_moves_no_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 < n <= a.len(),
        eliciting_since(a.take(n)),
        forall|i: int| n <= i < a.len() ==> unheard_act(#[trigger] a[i]),
        forall|i: int| n <= i <= a.len() ==> current_path(h, cfg, l, #[trigger] a.take(i)) == x,
    ensures
        idle_end(h, cfg, l, a) == idle_end(h, cfg, l, a.take(n)),
        eliciting_since(a),
    decreases a.len(),
{
    assert(a.take(a.len() as int) =~= a);
    if n < a.len() {
        let b = a.drop_last();
        assert(b.take(n) =~= a.take(n));
        assert forall|i: int| n <= i <= b.len() implies current_path(h, cfg, l, #[trigger] b.take(i)) == x by {
            assert(b.take(i) =~= a.take(i));
        }
        assert(b =~= a.take(b.len() as int));
        lemma_silence_moves_no_end(h, cfg, l, b, n, x);
        assert(a.last() == a[a.len() - 1]);
        lemma_unheard_rtt(h, cfg, l, a, x);
        lemma_unheard_tls(h, cfg, l, a);
        lemma_unheard_active(h, a);
        lemma_end_is(h, cfg, l, a, b, x);
    }
}

/// The server as it was: the client is silent from act `n` on, probes go out to it, and at the clock read `at` (act `i`), past the end that the idle
/// timeout had at act `n`, the server goes on with it. Refused, whatever the probes made of the backoff.
pub proof fn lemma_kept_through_silence_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, n: int, x: Addr)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        0 < n <= i,
        eliciting_since(l.acts.take(n)),
        forall|m: int| n <= m < i ==> unheard_act(#[trigger] l.acts[m]),
        forall|m: int| n <= m <= i ==> current_path(h, cfg, l, #[trigger] l.acts.take(m)) == x,
        idle_end(h, cfg, l, l.acts.take(n)) matches Some(t) && t <= time_of(h, l.acts.take(i)),
    ensures
        !woken_by(h, cfg, l),
{
    let a = l.acts.take(i);
    assert(a.take(n) =~= l.acts.take(n));
    assert forall|m: int| n <= m <= a.len() implies current_path(h, cfg, l, #[trigger] a.take(m)) == x by {
        assert(a.take(m) =~= l.acts.take(m));
    }
    lemma_silence_moves_no_end(h, cfg, l, a, n, x);
    lemma_kept_past_deadline_rejects(h, cfg, l, at, i, until);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
/// The closing and the draining period have no backoff either: a server that sleeps past three of the longest PTO is refused, whatever expired before.
pub proof fn lemma_end_with_backoff_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: int)
    requires
        a.len() > 0 && !(a.last() is Opened),
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), true) is None,
        time_of(h, a) + longest_ptos(h, cfg, l, a, a.len()) < until,
    ensures
        end_at(h, cfg, l, a, true) matches Some(d) && d < until,
{
    crate::closing_period::lemma_closed_bound(h, cfg, l, a, true);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
//# Errors that result in the connection being unusable, such as an
//# obvious violation of protocol semantics or corruption of state that
//# affects an entire connection, MUST be signaled using a
//# CONNECTION_CLOSE frame (Section 19.19).
/// MM-65 (fixed): a life that a refused packet begins had no address (`current_path` was `arbitrary()`), so its close could go
/// there and to no client. Now it goes to where that packet came from.
pub proof fn lemma_refused_birth_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() == 1,
        a[0] is Refused,
        ps.len() > 0 && ps[0].frames.len() > 0 && ps[0].frames[0] is ConnectionClose,
        ev_peer(h[at]) != ev_peer(h[a[0]->Refused_at]),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    hide(sent_allowed);
    assert(current_path(h, cfg, l, a) == ev_peer(h[a[0]->Refused_at]));
    assert(!probing(ps[0].frames));
    lemma_no_stay_at_birth(h, cfg, l, a, ev_peer(h[at]), ps);
    assert(!reverts_to_close(h, cfg, l, a, ev_peer(h[at]), ps)) by {
        reveal(reverts_to_close);
        assert(a[0] is Refused);
    }
    crate::critic::clauses::lemma_off_path_rejects(h, cfg, l, a, at, ps, gens, 0);
}

/// Before the first packet the connection was nowhere.
proof fn lemma_no_stay_at_birth(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        a.len() <= 1,
    ensures
        !stays_to_close(h, cfg, l, a, to, ps),
{
    reveal(stays_to_close);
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

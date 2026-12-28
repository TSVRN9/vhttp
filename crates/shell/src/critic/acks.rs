//! What the statement says of acknowledgments and of packets that elicit none (docs/areas, mastercheck): RFC 9000 §12.3,
//! §13.2 and RFC 9002 §7.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack_track::MAX_ACK_RANGES;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;

verus! {

/// Nothing in `ps` elicits an acknowledgment.
pub open spec fn elicits_none(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames)
}

/// MM-37 (fixed): with nothing opened that elicits an acknowledgment, a datagram that elicits nothing goes out (RFC 9000 §13.2.1).
pub proof fn lemma_ack_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        elicits_none(ps),
        !ending(h, cfg, l, a),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !eliciting(p.frames)),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// MM-38 (fixed): a padded packet, in flight though it elicits nothing (RFC 9002 §2), goes past the window (§7).
pub proof fn lemma_padding_past_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ps.len() > 0 && ps[0].padding > 0,
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) > cc(h, a, ev_peer(h[at])).cwnd,
        probes(h, a) == 0,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[0]).counts);
}

/// MM-39 (fixed), which was too strict: a packet number below `MAX_ACK_RANGES` runs of opened ones need not be known (§13.2.3).
pub proof fn lemma_every_number_kept_rejects(a: Seq<Act>, k: PacketKind, pn: u64, lows: Seq<u64>)
    requires
        lows.len() == MAX_ACK_RANGES,
        forall|i: int, j: int| 0 <= i < j < lows.len() ==> #[trigger] lows[i] < #[trigger] lows[j],
        forall|i: int| 0 <= i < lows.len() ==> pn < #[trigger] lows[i] && was_opened(a, k, lows[i]) && !was_opened(a, k, (lows[i] - 1) as u64),
    ensures
        forgotten(a, k, pn),
{
    assert(a.take(a.len() as int) =~= a);
    assert(below_runs(a, k, pn));
}

/// MM-134 (fixed), which was too strict: a number once below the least that is kept stays there (§12.3), also when what opens later joins
/// the runs above it to fewer.
pub proof fn lemma_minimum_falls_rejects(a: Seq<Act>, m: int, k: PacketKind, pn: u64)
    requires
        0 <= m <= a.len(),
        forgotten(a.take(m), k, pn),
    ensures
        forgotten(a, k, pn),
{
    let n = choose|n: int| 0 <= n <= a.take(m).len() && #[trigger] below_runs(a.take(m).take(n), k, pn);
    assert(a.take(m).take(n) =~= a.take(n));
}

/// What the first `m` acts opened, all did.
proof fn lemma_opened_upto(a: Seq<Act>, k: PacketKind, m: int)
    requires
        0 <= m <= a.len(),
    ensures
        forall|q: u64| #[trigger] was_opened(a.take(m), k, q) ==> was_opened(a, k, q),
{
    assert forall|q: u64| #[trigger] was_opened(a.take(m), k, q) implies was_opened(a, k, q) by {
        let i = choose|i: int| 0 <= i < a.take(m).len() && ((#[trigger] a.take(m)[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == q);
        assert(a[i] == a.take(m)[i]);
    }
}

/// And a number that was never below them is not forgotten, whatever opens later (MM-134, the other way).
pub proof fn lemma_kept_number_forgotten_rejects(a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        forall|m: int| 0 <= m <= a.len() ==> !#[trigger] below_runs(a.take(m), k, pn),
    ensures
        !forgotten(a, k, pn),
{
}

/// A full record whose lowest run is acknowledged is no reason to drop, nor one the server let go without its ACK: a packet passed over
/// with every ack-eliciting one opened before it acknowledged or `let_go`, and its number not below what is kept, is owed.
pub proof fn lemma_acked_record_drops_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen, p.pn),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        well_placed(h, cfg, l, a, b, at, p),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        forall|n: int| #![trigger b.take(n)] a.len() <= n <= b.len() ==> !forgotten(b.take(n), p.kind, p.pn) && all_acked(h, b.take(n), p.kind),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    assert forall|n: int| a.len() <= n <= b.len() implies !#[trigger] full_record(h, b.take(n), p.kind, p.pn) by {
        lemma_none_awaited(h, b.take(n), p.kind);
    }
    assert(!passed_over(h, cfg, l, a, b, at, off, p));
}

/// Nor is a record that only packets behind this one in the datagram filled: before them it was not full, so this one is owed.
pub proof fn lemma_filled_behind_drops_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain, m: int)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen, p.pn),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        well_placed(h, cfg, l, a, b, at, p),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        // act `m` opened a packet behind it, and the record had room until then
        a.len() <= m < b.len() && (b[m] matches Act::Opened { at: i, off: o, .. } && i == at && off < o),
        forall|n: int| a.len() <= n <= m ==> !#[trigger] full_record(h, b.take(n), p.kind, p.pn),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    lemma_not_filled(h, cfg, l, a, b, at, off, p, m);
    crate::critic::drops::lemma_owed_open(h, cfg, l, a, b, at, off, gen, p);
}

/// While `a` grows to `b`, a client may send `p` as it is (`misplaced`).
pub open spec fn well_placed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain) -> bool {
    forall|n: int| a.len() <= n <= b.len() ==> !#[trigger] misplaced(h, cfg, l, b.take(n), at, p)
}

proof fn lemma_not_filled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, m: int)
    requires
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        well_placed(h, cfg, l, a, b, at, p),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        a.len() <= m < b.len() && (b[m] matches Act::Opened { at: i, off: o, .. } && i == at && off < o),
        forall|n: int| a.len() <= n <= m ==> !#[trigger] full_record(h, b.take(n), p.kind, p.pn),
    ensures
        !passed_over(h, cfg, l, a, b, at, off, p),
{
    assert forall|n: int| a.len() <= n <= b.len() implies !(#[trigger] full_record(h, b.take(n), p.kind, p.pn) && in_order_at(b, n, at, off)) by {
        assert(b[m] is Opened);
    }
}

/// Nor is one that had room again when the packet's turn came: a packet in front of it in the datagram (act `m`) joined two runs.
pub proof fn lemma_room_again_drops_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain, m: int)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen, p.pn),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        well_placed(h, cfg, l, a, b, at, p),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        a.len() <= m < b.len() && (b[m] matches Act::Opened { at: i, off: o, .. } && i == at && o < off),
        forall|n: int| m < n <= b.len() ==> !#[trigger] full_record(h, b.take(n), p.kind, p.pn),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    assert forall|n: int| a.len() <= n <= b.len() implies !(#[trigger] full_record(h, b.take(n), p.kind, p.pn) && in_order_at(b, n, at, off)) by {
        assert(b[m] is Opened);
    }
    assert(!passed_over(h, cfg, l, a, b, at, off, p));
    crate::critic::drops::lemma_owed_open(h, cfg, l, a, b, at, off, gen, p);
}

/// Nor is a full record a reason to drop a number next to one opened, whatever waits for its ACK: it lengthens a run or joins two, and
/// takes no room (docs/rca/ full-record-drop-refused).
pub proof fn lemma_joining_number_drops_rejects(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, q: u64)
    requires
        was_opened(a, k, q),
        q + 1 == pn || pn + 1 == q,
        !forgotten(a, k, pn),
    ensures
        !full_record(h, a, k, pn),
{
}

/// That runs stood above the number once excuses no ACK of it if it was opened only after they had joined to fewer.
pub proof fn lemma_opened_after_unacked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, p: SpecPlain)
    requires
        0 <= i < a.len() && (a[i] matches Act::Opened { p: q, .. } && q == p),
        eliciting(p.frames),
        !discarded(h, cfg, l, a, p.kind),
        !acked_out(h, a, p.kind, p.pn),
        forall|m: int| 0 <= m <= a.len() && was_opened(a.take(m), p.kind, p.pn) ==> !#[trigger] below_runs(a.take(m), p.kind, p.pn),
    ensures
        unacked(h, cfg, l, a, i),
{
}

/// Every ack-eliciting packet of `k` opened is in an ACK frame sent, or `let_go`, so that no ACK of it is owed (`unacked`).
pub open spec fn all_acked(h: Seq<Ev>, a: Seq<Act>, k: PacketKind) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> p.kind == k && eliciting(
        p.frames,
    ) ==> acked_out(h, a, k, p.pn) || let_go(a, k, p.pn))
}

proof fn lemma_none_awaited(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        all_acked(h, a, k),
    ensures
        forall|s: Seq<u64>, i: int| !#[trigger] ack_awaited(h, a, k, s, i),
{
}

/// Fewer than `MAX_ACK_RANGES` runs hold nothing up: with number `m` the only one opened of `k`, no fresh number may be dropped so.
pub proof fn lemma_short_record_drops_rejects(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, m: u64)
    requires
        forall|q: u64| #[trigger] was_opened(a, k, q) ==> q == m,
    ensures
        !full_record(h, a, k, pn),
{
    assert forall|s: Seq<u64>, i: int| !#[trigger] ack_awaited(h, a, k, s, i) by {
        if ack_awaited(h, a, k, s, i) {
            assert(s[0] < s[1]);
            assert(was_opened(a, k, s[0]) && was_opened(a, k, s[1]));
        }
    }
    if forgotten(a, k, pn) {
        let m = choose|m: int| 0 <= m <= a.len() && #[trigger] below_runs(a.take(m), k, pn);
        lemma_opened_upto(a, k, m);
        let a = a.take(m);
        let s = choose|s: Seq<u64>| #[trigger] s.len() == MAX_ACK_RANGES && (forall|i: int, j: int|
            0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]) && forall|i: int|
            0 <= i < s.len() ==> pn < #[trigger] s[i] && was_opened(a, k, s[i]) && !was_opened(a, k, (s[i] - 1) as u64);
        assert(s[0] < s[1]);
        assert(was_opened(a, k, s[0]) && was_opened(a, k, s[1]));
    }
}

/// MM-40 (fixed), which was too strict: the server may wait by the longest PTO of the addresses it opened packets from (§10.2).
pub proof fn lemma_waits_at_least_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, n: nat)
    requires
        0 <= i < n <= a.len(),
        a[i] is Opened,
    ensures
        longest_ptos(h, cfg, l, a, n) >= 3 * rtt_base(rtt(h, cfg, l, a, ev_peer(h[a[i]->Opened_at])), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
    decreases n,
{
    if i < n - 1 {
        lemma_waits_at_least_rejects(h, cfg, l, a, i, (n - 1) as nat);
    }
}

/// An ACK frame with news after act `n`, which sent one for the same space, acknowledges a packet opened later.
proof fn lemma_news_after(a: Seq<Act>, ps: Seq<SpecOutPacket>, n: int, m: int)
    requires
        ps.len() == 1 && acks_news(a, ps),
        0 <= n < a.len() && a[n] is Sent && 0 <= m < a[n]->Sent_ps.len(),
        a[n]->Sent_ps[m].kind == ps[0].kind && holds_ack(a[n]->Sent_ps[m]),
    ensures
        exists|i: int| n < i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && eliciting(p.frames)),
{
    let (i, j) = choose|i: int, j: int| #[trigger] news_at(a, ps, i, j);
    assert(holds_ack(a[n]->Sent_ps[m]));
    assert(!(i < n));
}

/// What a datagram that elicits nothing, of a connection not ending, needs to be sent.
proof fn lemma_only_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        elicits_none(ps),
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        ending(h, cfg, l, a) || acks_news(a, ps),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Since packets containing only ACK frames are not congestion
//# controlled, an endpoint MUST NOT send more than one such packet in
//# response to receiving an ack-eliciting packet.
/// MM-78 (fixed): since act `n` sent an ACK frame for its space nothing came that elicits one, and yet a datagram goes out that elicits
/// nothing and closes nothing.
pub proof fn lemma_acks_without_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    n: int, m: int)
    requires
        ps.len() == 1 && elicits_none(ps),
        !ending(h, cfg, l, a),
        0 <= n < a.len() && a[n] is Sent && 0 <= m < a[n]->Sent_ps.len(),
        a[n]->Sent_ps[m].kind == ps[0].kind && holds_ack(a[n]->Sent_ps[m]),
        forall|i: int| n < i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !eliciting(p.frames)),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_only_news(h, cfg, l, a, at, ps, gens);
        lemma_news_after(a, ps, n, m);
    }
}

/// MM-100 (fixed), which was too strict: the client came from an address not validated yet and sent little, and the server spent three
/// times that on its challenge. The acknowledgement of what came may not go (RFC 9000 §8), so no wait is too long for its sake.
pub proof fn lemma_ack_no_room_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        !ending(h, cfg, l, a),
        !validated(h, a, current_path(h, cfg, l, a)),
        3 * bytes_from(h, cfg, l, h.len(), current_path(h, cfg, l, a)) < bytes_to(h, a, current_path(h, cfg, l, a)) + ack_datagram(1),
        due_at(h, cfg, l, a, t),
    ensures
        lost_at(h, cfg, l, a, t) || idle_at(h, cfg, l, a, true) == Some(t) || exists|k: PacketKind| #[trigger] pto_at(h, cfg, l, a, k) == Some(t) && may_answer(
            h,
            cfg,
            l,
            a,
        ),
{
    reveal(ack_room);
    assert forall|k: PacketKind| !#[trigger] ack_room(h, cfg, l, a, k) by {
        assert(run_starts(a, k, Seq::<u64>::empty()));
    }
}

/// With room for it, a server that sleeps past our max_ack_delay after an ack-eliciting packet, not yet acknowledged, is refused (§13.2.1).
pub proof fn lemma_ack_overslept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, i: int)
    requires
        !ending(h, cfg, l, a) && !mute(h, cfg, l, a),
        ack_room(h, cfg, l, a, PacketKind::OneRtt),
        0 <= i < a.len(),
        unacked(h, cfg, l, a, i),
        a[i]->Opened_p.kind is OneRtt,
        until matches Some(u) ==> u > time_of(h, a.take(i)) + cfg.params@.max_ack_delay * 1000,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let t = time_of(h, a.take(i)) + cfg.params@.max_ack_delay * 1000;
    assert(due_at(h, cfg, l, a, t));
    crate::critic::debt::lemma_wake_debt(h, cfg, l, a, until, t);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Wake(t));
}

/// The excuse is no wider than that: the client's packets came with no gap, so an ACK of them has one range and 87 bytes carry it. With so
/// many left by the limit, a server that sleeps past the delay is refused, though a longer ACK would not go.
pub proof fn lemma_ack_short_kept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, i: int)
    requires
        !ending(h, cfg, l, a) && !mute(h, cfg, l, a) && !too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        bytes_to(h, a, current_path(h, cfg, l, a)) + 87 <= 3 * bytes_from(h, cfg, l, h.len(), current_path(h, cfg, l, a)),
        forall|s: Seq<u64>| #[trigger] run_starts(a, PacketKind::OneRtt, s) ==> s.len() <= 1,
        0 <= i < a.len(),
        unacked(h, cfg, l, a, i),
        a[i]->Opened_p.kind is OneRtt,
        until matches Some(u) ==> u > time_of(h, a.take(i)) + cfg.params@.max_ack_delay * 1000,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(ack_room(h, cfg, l, a, PacketKind::OneRtt)) by {
        reveal(ack_room);
    }
    lemma_ack_overslept_rejects(h, cfg, l, a, until, i);
}

/// No probe of `k` is due when no probe timeout expired since act `n` sent an ack-eliciting packet of `k`, or since the beginning (`n < 0`).
pub proof fn lemma_no_probe_due(a: Seq<Act>, k: PacketKind, n: int)
    requires
        n < a.len(),
        n >= 0 ==> (a[n] matches Act::Sent { ps, .. } && probed_in(ps, k)),
        forall|i: int| 0 <= i < a.len() && i > n ==> !((#[trigger] a[i]) is Pto),
    ensures
        !probe_due(a, k),
    decreases a.len(),
{
    if a.len() > 0 && n < a.len() - 1 {
        let b = a.drop_last();
        assert(!(a[a.len() - 1] is Pto));
        assert forall|i: int| 0 <= i < b.len() && i > n implies !((#[trigger] b[i]) is Pto) by {
            assert(b[i] == a[i]);
        }
        lemma_no_probe_due(b, k, n);
    }
}

/// Fixed (`lemma_ping_loop_rejects`, RFC 9000 §13.2.1): a server that puts a PING beside each ACK. Its last such packet of the space was act `n`,
/// and no probe timeout expired since; whatever it opened since, ack-eliciting or not, the next one is refused. So of two peers that both do it
/// one stops, and the connection rests.
pub proof fn lemma_ping_loop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, x: quic::ack::SpecAck, n: int)
    requires
        0 <= j < ps.len(),
        ps[j].frames == seq![SpecFrame::Ack(x), SpecFrame::Ping],
        n < a.len(),
        n >= 0 ==> (a[n] matches Act::Sent { ps: qs, .. } && probed_in(qs, ps[j].kind)),
        forall|i: int| 0 <= i < a.len() && i > n ==> !((#[trigger] a[i]) is Pto),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
        !pings_kept(a.push(Act::Sent { at, ps, gens })),
{
    let fs = ps[j].frames;
    lemma_no_probe_due(a, ps[j].kind, n);
    assert(eliciting(fs)) by {
        assert(fs[1] is Ping);
    }
    assert(only_pings(fs));
    assert(!pings_due(a, ps));
    let b = a.push(Act::Sent { at, ps, gens });
    assert(!pings_kept(b)) by {
        reveal(pings_kept);
        assert(b[a.len() as int] == Act::Sent { at, ps, gens });
        assert(b.take(a.len() as int) =~= a);
    }
}

/// The bounds of that, on the same packet: it may go once a probe timeout expired, with packets opened since or none (`b`), and without
/// one beside a frame that elicits by itself; once it went, the next is refused.
pub proof fn lemma_ping_bounds_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, p: SpecOutPacket, q: SpecOutPacket, x: quic::ack::SpecAck,
    m: u64, at: int, gens: Seq<nat>)
    requires
        p.frames == seq![SpecFrame::Ack(x), SpecFrame::Ping],
        q.frames == seq![SpecFrame::Ack(x), SpecFrame::Ping, SpecFrame::MaxData(m)],
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]) is Opened,
    ensures
        ({
            let c = a.push(Act::Pto { k }) + b;
            let d = c.push(Act::Sent { at, ps: seq![p], gens });
            &&& pings_due(c, seq![p])
            &&& pings_due(a, seq![q])
            &&& !pings_due(d, seq![p])
            &&& !sent_allowed(h, cfg, l, d, at, seq![p], gens)
        }),
    decreases b.len(),
{
    let c = a.push(Act::Pto { k }) + b;
    let d = c.push(Act::Sent { at, ps: seq![p], gens });
    if b.len() == 0 {
        assert(c =~= a.push(Act::Pto { k }));
    } else {
        let b2 = b.drop_last();
        assert forall|i: int| 0 <= i < b2.len() implies (#[trigger] b2[i]) is Opened by {
            assert(b2[i] == b[i]);
        }
        lemma_ping_bounds_rejects(h, cfg, l, a, b2, k, p, q, x, m, at, gens);
        let c2 = a.push(Act::Pto { k }) + b2;
        assert(c.drop_last() =~= c2);
        assert(c.last() == b[b.len() - 1]);
        lemma_one_ping(p, x);
        assert(only_pings(seq![p][0].frames));
        assert(probe_due(c2, p.kind));
    }
    assert(!only_pings(q.frames)) by {
        assert(q.frames[2] == SpecFrame::MaxData(m));
        assert(ack_eliciting(spec_frame_type(q.frames[2])));
    }
    lemma_one_ping(p, x);
    assert(d.drop_last() =~= c);
    assert(probed_in(seq![p], p.kind)) by {
        assert(seq![p][0].frames[1] is Ping);
    }
    assert(!probe_due(d, p.kind));
    assert(only_pings(seq![p][0].frames));
}

proof fn lemma_one_ping(p: SpecOutPacket, x: quic::ack::SpecAck)
    requires
        p.frames == seq![SpecFrame::Ack(x), SpecFrame::Ping],
    ensures
        only_pings(p.frames),
{
    assert(p.frames[1] is Ping);
    assert(ack_eliciting(spec_frame_type(p.frames[1])));
}

/// An accepted life is within the clause.
pub proof fn lemma_life_pings(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        pings_kept(l.acts),
{
    hide(act_ok);
    reveal(pings_kept);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> pings_due(l.acts.take(n), ps)) by {
        lemma_act_pings(h, cfg, l, l.acts.take(n), l.acts[n]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_act_pings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
    ensures
        x matches Act::Sent { ps, .. } ==> pings_due(a, ps),
{
    hide(pings_due);
    if let Act::Sent { at, ps, gens } = x {
        assert(sent_allowed(h, cfg, l, a, at, ps, gens));
        lemma_allowed_pings(h, cfg, l, a, at, ps, gens);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_allowed_pings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        pings_due(a, ps),
{
    hide(pings_due);
}

} // verus!

//! RFC 9000 §14.2: when the server determines that a path carries no 1200 bytes, and what it may send there then (`master::small`). The
//! breaches are refused: a PING or data on such a path, a server that never determines, one that does it with no ground or too early. What
//! our server does is accepted: a probe, a close, and data that went there before the determination
//! (docs/rca/2026-12-28-small-before-determined.md).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

// ---------------------------------------------------------------------------------------------------------------------
// From the act on
// ---------------------------------------------------------------------------------------------------------------------

/// An act of the server's alone adds nothing to what came and what went.
proof fn lemma_small_adds_none(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    ensures
        a.push(Act::Small { to: x }).drop_last() == a,
        frames_in(h, a.push(Act::Small { to: x })) == frames_in(h, a),
        carried_full(h, a.push(Act::Small { to: x }), x) ==> carried_full(h, a, x),
{
    let b = a.push(Act::Small { to: x });
    assert(b.drop_last() =~= a);
    assert(frames_in(h, b) =~= frames_in(h, a));
    if carried_full(h, b, x) {
        if exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        } else {
            let i = choose|i: int| 0 <= i < b.len() && #[trigger] challenged(h, b, i, x, true) && ev_data(h[b[i]->Sent_at]).len() >= 1200
                && forall|m: int| i < m < b.len() ==> #[trigger] b[m] != (Act::Dropped { to: x });
            assert(a[i] == b[i]);
            assert(challenged(h, a, i, x, true));
            assert forall|m: int| i < m < a.len() implies #[trigger] a[m] != (Act::Dropped { to: x }) by {
                assert(b[m] == a[m]);
            }
        }
    }
}

/// The duty of §14.2 begins with the act, at once.
pub proof fn lemma_small_begins(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        small_ok(h, cfg, l, a, x),
    ensures
        found_small(h, a.push(Act::Small { to: x }), x),
{
    reveal(small_ok);
    reveal(found_small);
    let b = a.push(Act::Small { to: x });
    lemma_small_adds_none(h, a, x);
    assert(b[a.len() as int] == (Act::Small { to: x }) && path_kept(b, a.len() as int, x));
}

/// The rule was "a path does not fail while the client goes on using it". It refused our server: the client answers from `x` after the shortest wait,
/// the server finds `x` too small by the longest, and goes on at `y`, the address validated last, where the client may still be reached (RFC 9000
/// §9.3.2). From the act on the connection is there.
pub proof fn lemma_small_path_stays_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr)
    requires
        a.len() > 0,
        small_ok(h, cfg, l, a, x),
        current_path(h, cfg, l, a) == x,
        last_valid(h, cfg, l, a.push(Act::Small { to: x }), a.push(Act::Small { to: x }).len()) == Some(y),
    ensures
        current_path(h, cfg, l, a.push(Act::Small { to: x })) == y,
{
    let b = a.push(Act::Small { to: x });
    lemma_small_begins(h, cfg, l, a, x);
    assert(b.drop_last() =~= a && b.last() == (Act::Small { to: x }) && b.len() > 1);
    assert(path_failed(h, cfg, l, b, current_path(h, cfg, l, b.drop_last())));
}

/// `sent_allowed` asks `small_kept`.
proof fn lemma_not_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        !small_kept(h, cfg, l, a, ev_peer(h[at]), ps, ev_data(h[at]).len()),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// RT4-4 (fixed): a PING goes to a path found to carry no 1200 bytes, in a datagram that probes for no such size.
pub proof fn lemma_small_path_ping_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        found_small(h, a, ev_peer(h[at])),
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && ps[j].frames[i] == SpecFrame::Ping,
        ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(!small_kept(h, cfg, l, a, ev_peer(h[at]), ps, ev_data(h[at]).len())) by {
        reveal(small_kept);
    }
    lemma_not_kept(h, cfg, l, a, at, ps, gens);
}

/// Bytes of a stream, or an acknowledgement, go there, in a datagram of any size, beside a probe or not.
pub proof fn lemma_small_path_data_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        found_small(h, a, ev_peer(h[at])),
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] is Stream || ps[j].frames[i] is Ack),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(!small_kept(h, cfg, l, a, ev_peer(h[at]), ps, ev_data(h[at]).len())) by {
        reveal(small_kept);
    }
    lemma_not_kept(h, cfg, l, a, at, ps, gens);
}

/// A datagram of closes is spared, of any size, determined or not: `sent_allowed`'s clause lets it go.
pub proof fn lemma_small_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, ps: Seq<SpecOutPacket>, len: nat)
    requires
        only_closes(ps),
    ensures
        small_kept(h, cfg, l, a, x, ps, len),
{
    reveal(small_kept);
}

/// So is a probe of 1200 bytes with a PATH_CHALLENGE, once the determination is made; and one byte less is not.
pub proof fn lemma_small_probe(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, p: SpecOutPacket, d: Seq<u8>)
    requires
        found_small(h, a, x),
    ensures
        small_kept(h, cfg, l, a, x, seq![SpecOutPacket { frames: seq![SpecFrame::PathChallenge(d)], ..p }], 1200),
        !small_kept(h, cfg, l, a, x, seq![SpecOutPacket { frames: seq![SpecFrame::PathChallenge(d)], ..p }], 1199),
{
    reveal(small_kept);
    reveal(small_overdue);
    let q = seq![SpecOutPacket { frames: seq![SpecFrame::PathChallenge(d)], ..p }];
    assert(q[0].frames[0] is PathChallenge);
}

// ---------------------------------------------------------------------------------------------------------------------
// When it has to come
// ---------------------------------------------------------------------------------------------------------------------

/// The server never determines it: the check for 1200 bytes, act `n`, went out to a path validated before, the longest wait for its answer is
/// over, and no act says that the path is too small. Whatever goes there but a close is refused, a probe too: so a server cannot put it off by asking
/// again.
pub proof fn lemma_never_determines_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, n: int)
    requires
        validated(h, a, ev_peer(h[at])) && !carried_full(h, a, ev_peer(h[at])),
        check_spent(h, cfg, l, a, n, ev_peer(h[at])),
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Small),
        !only_closes(ps),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(!small_kept(h, cfg, l, a, ev_peer(h[at]), ps, ev_data(h[at]).len())) by {
        reveal(small_kept);
        reveal(small_overdue);
        reveal(found_small);
    }
    lemma_not_kept(h, cfg, l, a, at, ps, gens);
}

/// What has to come may come: the two clauses leave no moment at which a server can neither determine it nor go on.
pub proof fn lemma_overdue_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        small_overdue(h, cfg, l, a, x),
        a.len() > 0 && !(a.last() is Gone),
    ensures
        act_ok(h, cfg, l, a, Act::Small { to: x }),
{
    assert(small_ok(h, cfg, l, a, x)) by {
        reveal(small_overdue);
        reveal(small_ok);
        let n = choose|n: int| #[trigger] check_spent(h, cfg, l, a, n, x);
        assert(full_unanswered(h, a, n, x) && wait_over(h, cfg, l, a, n, x));
    }
}

/// The rule was "a path is too small once the shortest wait is over". It refused our server (docs/rca/2026-12-28-small-before-determined.md): the
/// client moved from a path with a long round trip to `x`, the check for 1200 bytes was lost there, act `n`, and the server, which waits by the
/// longest PTO of its paths, answers a request on `x` before it gives the check up.
pub proof fn lemma_small_by_shortest_wait_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int, ps: Seq<SpecOutPacket>, len: nat)
    requires
        validated(h, a, x) && !carried_full(h, a, x) && small_at(h, cfg, l, a, n, x),
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Small),
        // the check is the first datagram of 1200 bytes with a challenge that went there, and the longest PTO is not over since
        forall|i: int| 0 <= i < n ==> !#[trigger] full_unanswered(h, a, i, x),
        forall|i: int| n <= i < a.len() && #[trigger] a[i] is Sent ==> time_of(h, a) < ev_now(h[a[i]->Sent_at]) + longest_ptos(h, cfg, l, a, a.len()),
    ensures
        too_small(h, cfg, l, a, x),
        small_kept(h, cfg, l, a, x, ps, len),
{
    reveal(small_kept);
    reveal(small_overdue);
    reveal(found_small);
    assert forall|i: int| !#[trigger] check_spent(h, cfg, l, a, i, x) by {
        if check_spent(h, cfg, l, a, i, x) {
            assert(full_unanswered(h, a, i, x));
            assert(a[i] is Sent);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// When it may
// ---------------------------------------------------------------------------------------------------------------------

/// A determination that nothing calls for frees the server of all that it owes on the path (`too_small`), so it needs its ground: no
/// challenge of 1200 bytes was waited for.
pub proof fn lemma_small_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        forall|n: int| #[trigger] full_unanswered(h, a, n, x) ==> !wait_over(h, cfg, l, a, n, x),
    ensures
        !act_ok(h, cfg, l, a, Act::Small { to: x }),
{
    assert(!small_ok(h, cfg, l, a, x)) by {
        reveal(small_ok);
    }
}

/// Nor of a path that carried 1200 bytes: a challenge to it that found nobody says nothing of its size (RFC 9000 §9.3.3).
pub proof fn lemma_small_of_full_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        carried_full(h, a, x),
    ensures
        !act_ok(h, cfg, l, a, Act::Small { to: x }),
        !found_small(h, a, x),
        !small_overdue(h, cfg, l, a, x),
{
    assert(!small_ok(h, cfg, l, a, x)) by {
        reveal(small_ok);
    }
    reveal(found_small);
    reveal(small_overdue);
}

// ---------------------------------------------------------------------------------------------------------------------
// A new path after the old one was forgotten
// ---------------------------------------------------------------------------------------------------------------------

/// The path to `x` was forgotten just now. What comes from there next is on a new path: the old determination does not bind it, and no challenge
/// to the old one makes another due, or allows one.
pub proof fn lemma_forgotten_is_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    ensures
        !found_small(h, a.push(Act::Dropped { to: x }), x),
        !small_overdue(h, cfg, l, a.push(Act::Dropped { to: x }), x),
        !act_ok(h, cfg, l, a.push(Act::Dropped { to: x }), Act::Small { to: x }),
{
    let b = a.push(Act::Dropped { to: x });
    assert(b[a.len() as int] == (Act::Dropped { to: x }));
    assert forall|n: int| n < a.len() implies !#[trigger] path_kept(b, n, x) by {
        assert(b[a.len() as int] == (Act::Dropped { to: x }));
    }
    assert(!found_small(h, b, x)) by {
        reveal(found_small);
        assert forall|n: int| 0 <= n < b.len() && #[trigger] b[n] == (Act::Small { to: x }) implies !path_kept(b, n, x) by {}
    }
    assert forall|n: int| !#[trigger] full_unanswered(h, b, n, x) by {
        if n == a.len() {
            assert(!challenged(h, b, n, x, false));
        }
    }
    assert(!small_overdue(h, cfg, l, b, x)) by {
        reveal(small_overdue);
    }
    assert(!small_ok(h, cfg, l, b, x)) by {
        reveal(small_ok);
    }
}

/// The way out that this leaves is shut: a server that forgets the path it found too small, to send there as on a new one. A path that was
/// validated is not forgotten (`drop_ok`).
pub proof fn lemma_small_forgotten_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        small_ok(h, cfg, l, a, x),
    ensures
        !act_ok(h, cfg, l, a.push(Act::Small { to: x }), Act::Dropped { to: x }),
{
    let b = a.push(Act::Small { to: x });
    lemma_small_adds_none(h, a, x);
    assert(validated(h, a, x)) by {
        reveal(small_ok);
    }
    assert(validated(h, b, x)) by {
        if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
            assert(b[i] == a[i]);
        } else {
            let (c, d) = (since_drop(a, x), since_drop(b, x));
            assert(d == c.push(Act::Small { to: x }));
            assert(d.drop_last() =~= c);
            assert(frames_in(h, d) =~= frames_in(h, c));
            assert(frames_out(h, d) =~= frames_out(h, c));
        }
    }
    assert(b.len() > 0);
}

/// Every lemma above that is no breach, for `critic::lemma_open_findings`; and two of the breaches.
pub proof fn lemma_small_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecOutPacket, x: Addr, n: int, d: Seq<u8>)
{
    let ps = seq![p];
    if small_ok(h, cfg, l, a, x) {
        lemma_small_begins(h, cfg, l, a, x);
        lemma_small_probe(h, cfg, l, a.push(Act::Small { to: x }), x, p, d);
    }
    if small_overdue(h, cfg, l, a, x) && a.len() > 0 && !(a.last() is Gone) {
        lemma_overdue_may(h, cfg, l, a, x);
    }
    lemma_forgotten_is_new(h, cfg, l, a, x);
    if ev_peer(h[at]) == x && ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM && found_small(h, a, x) && p.frames.len() > 0 && p.frames[0] == SpecFrame::Ping {
        lemma_small_path_ping_rejects(h, cfg, l, a, at, ps, seq![0nat], 0, 0);
    }
    if ev_peer(h[at]) == x && validated(h, a, x) && !carried_full(h, a, x) && check_spent(h, cfg, l, a, n, x) && (forall|i: int|
        0 <= i < a.len() ==> !((#[trigger] a[i]) is Small)) && !only_closes(ps) {
        lemma_never_determines_rejects(h, cfg, l, a, at, ps, seq![0nat], n);
    }
}

} // verus!

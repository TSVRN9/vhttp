//! A server that is never idle (docs/areas, mastercheck): what the statement asks of it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

/// `d` is owed at each clock read from the `m`-th to the last one it may be, and no turn's pool was at fault.
pub open spec fn owed_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, d: Duty) -> bool {
    let c = clocks(h);
    let n = m + stall_turns() * rounds(cfg, d);
    &&& 0 <= m && n < c.len()
    &&& forall|k: int| m <= k <= n ==> #[trigger] owes_at(h, cfg, ls[j], c[k], d)
    &&& forall|q: int| c[m] <= q < c[n] ==> !#[trigger] unlucky(h, ls, q)
}

/// MM-64 (fixed): a server that is never idle ignores a whole request, or a due ACK, probe or close, while it does other things.
pub proof fn lemma_never_answered_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, d: Duty)
    requires
        0 <= j < ls.len(),
        owed_on(h, cfg, ls, j, m, d),
    ensures
        !accounts(h, cfg, ls),
{
    let c = clocks(h);
    assert(owes_at(h, cfg, ls[j], c[m], d));
    assert(!moves(h, cfg, ls, j, m, d));
}

/// What `d` waits for is missing at the clock read `h[at]`: bytes of another response wait, or the window is full.
pub open spec fn held_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, d: Duty) -> bool {
    until_tick(l, at) matches Some(a) && match d {
        Duty::Reply(_) => clogged(h.take(at), l, a),
        Duty::Stream(..) | Duty::Crypto(..) | Duty::Done | Duty::Challenge | Duty::Reset(_) | Duty::Retire(_) | Duty::Credit(_) | Duty::Echo(
            ..,
        ) => !may_go(h.take(at), cfg, l, a),
        _ => false,
    }
}

/// It is, at one clock read of the stretch from the `m`-th.
pub open spec fn once_held_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, d: Duty) -> bool {
    exists|k: int| m < k <= m + stall_turns() * rounds(cfg, d) && #[trigger] held_up(h, cfg, l, clocks(h)[k], d)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a HANDSHAKE_DONE
//# frame as soon as the handshake is complete.
/// MM-74: `moves` is content with one clock read at which `d` is not owed, and what cannot go at that moment is not. So a server
/// need never answer request `id` while the client makes others: one of their responses half sent, once in the stretch, is enough. It
/// need never send HANDSHAKE_DONE, a reset or credit either, if it fills the window with other data once in the stretch.
pub proof fn lemma_excused_by_others(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, d: Duty)
    requires
        0 <= j < ls.len(),
        forall|m: int| 0 <= m && m + stall_turns() * rounds(cfg, d) < clocks(h).len() ==> #[trigger] once_held_up(h, cfg, ls[j], m, d),
    ensures
        forall|m: int| 0 <= m < clocks(h).len() ==> #[trigger] moves(h, cfg, ls, j, m, d),
{
    assert forall|m: int| 0 <= m < clocks(h).len() implies #[trigger] moves(h, cfg, ls, j, m, d) by {
        if m + stall_turns() * rounds(cfg, d) < clocks(h).len() {
            assert(once_held_up(h, cfg, ls[j], m, d));
            let k = choose|k: int| m < k <= m + stall_turns() * rounds(cfg, d) && #[trigger] held_up(h, cfg, ls[j], clocks(h)[k], d);
            assert(!owes_at(h, cfg, ls[j], clocks(h)[k], d));
        }
    }
}

/// At the clock read `h[at]` one answer to challenge `x` is on its way: more came than were answered.
pub open spec fn one_behind(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, x: Seq<u8>, y: Addr) -> bool {
    until_tick(l, at) matches Some(a) && !(a.last() is Gone) && {
        let g = h.take(at);
        &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && may_go(g, cfg, l, a) && roomy(g, cfg, l, a, g.len(), y)
        &&& times_at(frames_out(g, a), SpecFrame::PathResponse(x), y) + 1 == times_at(frames_in(g, a), SpecFrame::PathChallenge(x), y)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# An endpoint SHOULD NOT probe a new path with packets containing a
//# PATH_CHALLENGE frame more frequently than it would send an Initial
//# packet.
/// MM-75, too strict: a duty that comes back is one duty (`Echo(x, y)`; `Credit` and `Probe` likewise). A client that sends the
/// challenge `x` in every packet, which a server cannot help, is answered each time a turn later, and the server is refused.
pub proof fn lemma_answered_late_refused(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, x: Seq<u8>, y: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m && m + stall_turns() < clocks(h).len(),
        forall|k: int| m <= k <= m + stall_turns() ==> one_behind(h, cfg, ls[j], #[trigger] clocks(h)[k], x, y),
        forall|q: int| clocks(h)[m] <= q < clocks(h)[m + stall_turns()] ==> !#[trigger] unlucky(h, ls, q),
    ensures
        !accounts(h, cfg, ls),
{
    let d = Duty::Echo(x, y);
    assert forall|k: int| m <= k <= m + stall_turns() * rounds(cfg, d) implies #[trigger] owes_at(h, cfg, ls[j], clocks(h)[k], d) by {
        assert(one_behind(h, cfg, ls[j], clocks(h)[k], x, y));
    }
    lemma_never_answered_rejects(h, cfg, ls, j, m, d);
}

/// None of the pool `h[r]` was in use when the turn that drew it began, and thirteen of its draws are IDs of ours by the end.
pub open spec fn used_later(h: Seq<Ev>, ls: Seq<Life>, r: int) -> bool {
    &&& h[r] is Rand
    &&& forall|j: int, a: Seq<Act>, c: int| 0 <= j < ls.len() && until_tick(ls[j], tick_of(h, r)) == Some(a) && 0 <= c < n_cands() ==> !#[trigger] ours(
        h,
        ls[j],
        a,
        cand(ev_rand(h[r]), c),
    )
    &&& forall|c: int| 0 <= c <= DRAW_K ==> exists|j: int| 0 <= j < ls.len() && ours(h, #[trigger] ls[j], ls[j].acts, #[trigger] cand(ev_rand(h[r]), c))
}

/// MM-66: `unlucky` excuses a turn whose pool held too few IDs not in use "already", but looks for them among all the acts there
/// ever are. So a server may leave the datagram `h[at]` unread, whatever it is, and issue the turn's draws afterwards, which
/// makes the turn one that had none to give. It also takes the turn out of `moves`.
pub proof fn lemma_excused_later(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, r: int)
    requires
        tick_of(h, at) < r < at,
        used_later(h, ls, r),
    ensures
        received_ok(h, cfg, ls, at),
{
    let bytes = ev_rand(h[r]);
    let all = vstd::set_lib::set_int_range(0, n_cands());
    let bad = all.filter(
        |c: int| (exists|j: int| 0 <= j < ls.len() && #[trigger] ours(h, ls[j], ls[j].acts, cand(bytes, c))) || exists|c2: int|
            0 <= c2 < n_cands() && c2 != c && #[trigger] cand(bytes, c2) == cand(bytes, c),
    );
    let some = vstd::set_lib::set_int_range(0, DRAW_K + 1);
    vstd::set_lib::lemma_int_range(0, n_cands());
    vstd::set_lib::lemma_int_range(0, DRAW_K + 1);
    assert forall|c: int| some.contains(c) implies bad.contains(c) by {
        let j = choose|j: int| 0 <= j < ls.len() && ours(h, #[trigger] ls[j], ls[j].acts, cand(bytes, c));
        assert(ours(h, ls[j], ls[j].acts, cand(bytes, c)));
    }
    vstd::set_lib::lemma_len_subset(some, bad);
    assert(unlucky(h, ls, r));
}

/// The findings about `moves`, for `lemma_open_findings`.
pub proof fn lemma_busy_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, d: Duty, x: Seq<u8>, y: Addr) {
    let ls = Seq::empty().push(l);
    if forall|m: int| 0 <= m && m + stall_turns() * rounds(cfg, d) < clocks(h).len() ==> #[trigger] once_held_up(h, cfg, l, m, d) {
        lemma_excused_by_others(h, cfg, ls, 0, d);
    }
    if 0 <= m && m + stall_turns() < clocks(h).len() && (forall|k: int|
        m <= k <= m + stall_turns() ==> one_behind(h, cfg, l, #[trigger] clocks(h)[k], x, y)) && forall|q: int|
        clocks(h)[m] <= q < clocks(h)[m + stall_turns()] ==> !#[trigger] unlucky(h, ls, q) {
        lemma_answered_late_refused(h, cfg, ls, 0, m, x, y);
    }
}

} // verus!

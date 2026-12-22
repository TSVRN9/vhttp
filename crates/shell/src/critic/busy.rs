//! A server that is never idle (docs/areas, mastercheck): what the statement asks of it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// The server never waits for a datagram: one is always there, from this client or another.
pub open spec fn never_idle(h: Seq<Ev>) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept, .. } ==> slept is None)
}

/// In the `stall_turns()` turns from the `m`-th, the connection opens a packet, a PING say.
pub open spec fn hears(h: Seq<Ev>, l: Life, m: int) -> bool {
    let c = clocks(h);
    until_tick(l, c[m]) matches Some(a) ==> exists|i: int|
        a.len() <= i < in_turn(h, l, c[m + stall_turns()]).len() && (#[trigger] l.acts[i]) is Opened
}

/// The request on `id` is there in full, and no response to it exists.
pub open spec fn ignored(h: Seq<Ev>, cfg: SpecConfig, l: Life, id: u64) -> bool {
    owed_reply(h, cfg, l.acts, id) is Some && !l.out.contains_key(id)
}

/// MM-64: such a server owes no request a response, however long it is ignored: `asleep_ok` binds only a server that waits, and
/// `moves` is content with any act, so with taking in the client's next packet. The two conclusions are all that `accounts` and
/// `life_ok` have on progress. The same goes for an ACK, a probe timeout, the idle timeout and a close that is due.
pub proof fn lemma_never_answered(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, id: u64)
    requires
        0 <= j < ls.len(),
        never_idle(h),
        ignored(h, cfg, ls[j], id),
        forall|m: int| 0 <= m && m + stall_turns() < clocks(h).len() ==> #[trigger] hears(h, ls[j], m),
    ensures
        forall|m: int| 0 <= m && m + stall_turns() < clocks(h).len() ==> #[trigger] moves(h, cfg, ls, j, m),
        forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(ls[j], at)
            matches Some(a) ==> asleep_ok(h.take(at), cfg, ls[j], a, until))),
        !answered(h, cfg, ls[j], ls[j].acts, id),
{
    assert forall|m: int| 0 <= m && m + stall_turns() < clocks(h).len() implies #[trigger] moves(h, cfg, ls, j, m) by {
        assert(hears(h, ls[j], m));
    }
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

} // verus!

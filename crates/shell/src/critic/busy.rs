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

} // verus!

//! Master clause E1, the shell's half: whenever a turn begins, so whenever the server sleeps, every connection has been
//! asked for datagrams until it had none to give (`all_dry`). A turn's unit moves one connection, which the turn then polls
//! until `transmit` returns none (`polled_out`); the others stand as the turn that last moved them left them. What a
//! connection owes when `transmit` returned none is quic's half.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api_spec::qs_step::transmit_step;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The last thing that moved the connection `q` is a `transmit`, no later than `now`, that had nothing to send.
pub open spec fn dry(q: SpecQuicServer, now: u64) -> bool {
    exists|q0: SpecQuicServer, t: u64| t <= now && #[trigger] transmit_step(q0, t, q, None, Seq::empty())
}

/// E1: `dry` of every connection.
#[verifier::opaque]
pub open spec fn all_dry(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> dry(s.slots[c].q, s.last_now)
}

/// The slot a unit on slot `c` leaves to transmit (`r`) is `c`, unless its connection is gone or nothing moved.
pub open spec fn left_to(old: SpecServer, c: ConnId, r: Option<ConnId>, new: SpecServer) -> bool {
    r == Some(c) || !new.slots.contains_key(c) || new.slots == old.slots
}

/// Every connection but `touched` is one that was there, as it was.
#[verifier::opaque]
pub open spec fn others_kept(old: SpecServer, touched: Option<ConnId>, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] new.slots.contains_key(c) && touched != Some(c) ==> old.slots.contains_key(c) && new.slots[c].q
        == old.slots[c].q
}

pub proof fn lemma_others_kept(old: SpecServer, c: ConnId, r: Option<ConnId>, new: SpecServer)
    requires
        units_frame(old, new, Some(c)),
        left_to(old, c, r, new),
    ensures
        others_kept(old, r, new),
{
    reveal(others_kept);
}

/// Nothing moved.
pub proof fn lemma_others_same(old: SpecServer, new: SpecServer)
    requires
        new.slots == old.slots,
    ensures
        others_kept(old, None, new),
{
    reveal(others_kept);
}

/// No connection yet.
pub proof fn lemma_dry_new(s: SpecServer)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
    ensures
        all_dry(s),
{
    reveal(all_dry);
}

/// Only the clock and the history moved.
pub proof fn lemma_dry_later(old: SpecServer, new: SpecServer)
    requires
        all_dry(old),
        new.slots == old.slots,
        old.last_now <= new.last_now,
    ensures
        all_dry(new),
{
    reveal(all_dry);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies dry(new.slots[c].q, new.last_now) by {
        let q = old.slots[c].q;
        let (q0, t) = choose|q0: SpecQuicServer, t: u64| t <= old.last_now && #[trigger] transmit_step(q0, t, q, None, Seq::empty());
        assert(transmit_step(q0, t, new.slots[c].q, None, Seq::empty()));
    }
}

/// The transmit of the connection a unit touched, until it had nothing to send; the rest as it was.
#[verifier::opaque]
pub open spec fn drained(v3: SpecServer, touched: Option<ConnId>, v4: SpecServer) -> bool {
    match touched {
        Some(c) => units_frame(v3, v4, Some(c)) && polled_out(c, v3.last_now, v4),
        None => v4 == v3,
    }
}

/// A turn: its clock and random draw recorded (`v2`), its unit (`v3`), the transmit of the connection that touched (`v4`).
pub proof fn lemma_dry_turn(v0: SpecServer, v2: SpecServer, touched: Option<ConnId>, v3: SpecServer, v4: SpecServer)
    requires
        all_dry(v0),
        v2.slots == v0.slots,
        v0.last_now <= v2.last_now,
        others_kept(v2, touched, v3),
        v3.last_now == v2.last_now,
        drained(v3, touched, v4),
    ensures
        all_dry(v4),
{
    lemma_dry_later(v0, v2);
    reveal(all_dry);
    reveal(others_kept);
    reveal(drained);
    assert forall|c: ConnId| #[trigger] v4.slots.contains_key(c) implies dry(v4.slots[c].q, v4.last_now) by {
        if touched == Some(c) {
            let q0 = choose|q0: SpecQuicServer| #[trigger] transmit_step(q0, v3.last_now, v4.slots[c].q, None, Seq::empty());
            assert(transmit_step(q0, v3.last_now, v4.slots[c].q, None, Seq::empty()));
        } else {
            assert(v3.slots.contains_key(c));
            assert(v2.slots.contains_key(c));
        }
    }
}

} // verus!

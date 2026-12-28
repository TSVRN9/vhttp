//! What clients that have proved nothing can hold, over the server's run (`share_ok`, a conjunct of `server_ok_run`).
//! `admitted_ok` and `initial_adm` limit one step; here is what they come to at every view, whatever the network sent (the
//! bytes where each slot is within its cap, `mem_ok`: boot and every turn ensure it of the view they end at, `mem_shipped`):
//! - at most `RETRY_THRESHOLD` (64) of the `MAX_CONNS` (102) slots are in their handshake, so 38 are out of reach of any
//!   client that does not finish one;
//! - at most `retry_hs_at()` (8) of those were created for an Initial without a valid Retry token (`unproven`): a sender of
//!   forged source addresses, which never sees a token, holds at most 8 slots, 110,198,784 bytes of the slots' memory.
//!
//! Not limited here: how many slots one validated address holds, in a handshake or past it (row `mem-per-address`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use crate::compose::lemma_units_frame;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use crate::cost::{lemma_mem_values, lemma_slots_mem_bound};
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p10a::retry_hs_at;
#[allow(unused_imports)]
use quic::api_spec::p10a::Token;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Unit `u` from `s` is a datagram whose sender showed no valid token: nothing says that its source address is its own.
pub open spec fn no_token(s: SpecServer, u: Unit) -> bool {
    u matches Unit::Datagram { d, from, now, .. } && !(token_of(s, d, from, now) is Valid)
}

/// The slots of view `i` created without a valid token whose handshake is still in progress: the client has not shown
/// that it receives at its address, by a token (RFC 9000 §8.1.2) or by finishing the handshake (§8.1).
pub open spec fn unproven(run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> Set<ConnId>
    decreases i,
{
    if i <= 0 {
        Set::empty()
    } else {
        let before = unproven(run, units, i - 1);
        handshakes(run[i]).filter(
            |c: ConnId|
                if run[i - 1].slots.contains_key(c) {
                    before.contains(c)
                } else {
                    no_token(run[i - 1], units[i - 1])
                },
        )
    }
}

/// The memory of the slots `cs` of `s`.
pub open spec fn slots_held(s: SpecServer, cs: Set<ConnId>) -> nat {
    slots_mem(s.slots.restrict(cs))
}

/// View `i`'s shares: slots in a handshake, and those of them created without a token; with their memory where every
/// slot is within its cap (`mem_ok`, an invariant of the units), in bytes: 64 and 8 times 13,774,848.
pub open spec fn share_at(run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    &&& run[i].slots.dom().finite()
    &&& handshakes(run[i]).len() <= RETRY_THRESHOLD
    &&& unproven(run, units, i).len() <= retry_hs_at()
    &&& unproven(run, units, i).subset_of(handshakes(run[i]))
    &&& mem_ok(run[i]) ==> slots_held(run[i], handshakes(run[i])) <= 881_590_272 && slots_held(run[i], unproven(run, units, i))
        <= 110_198_784
}

/// `share_at` at every view.
#[verifier::opaque]
pub open spec fn share_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < run.len() ==> #[trigger] share_at(run, units, i)
}

proof fn lemma_held(s: SpecServer, cs: Set<ConnId>, k: nat)
    requires
        mem_ok(s),
        s.slots.dom().finite(),
        cs.subset_of(s.slots.dom()),
        cs.len() <= k,
    ensures
        slots_held(s, cs) <= k * 13_774_848,
{
    let m = s.slots.restrict(cs);
    assert(m.dom() =~= cs);
    lemma_mem_values();
    quictls::api::lemma_qs_cost_values();
    assert forall|c: ConnId| #[trigger] m.contains_key(c) implies m[c].mem <= 13_774_848 by {
        assert(s.slots.contains_key(c));
    }
    lemma_slots_mem_bound(m, k, 13_774_848);
}

/// A slot that is new after a unit is `slot`, and was admitted: its Initial's token is valid, or fewer than
/// `retry_hs_at()` handshakes were in progress.
proof fn lemma_created(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        handshakes(old).len() < RETRY_THRESHOLD,
        no_token(old, u) ==> handshakes(old).len() < retry_hs_at(),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
        },
        _ => {},
    }
}

/// One step: `unproven` and the handshakes grow by the created slot at most.
proof fn lemma_share_step(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
        run.len() == units.len() + 1,
        unit_ok(run[i], units[i], run[i + 1]),
        forall|c: ConnId| #[trigger] conn_ok(run, c),
        share_at(run, units, i),
    ensures
        share_at(run, units, i + 1),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (h0, h1) = (handshakes(old), handshakes(new));
    let (p0, p1) = (unproven(run, units, i), unproven(run, units, i + 1));
    let slot = lemma_units_frame(old, u, new);
    assert forall|c: ConnId| old.slots.contains_key(c) && #[trigger] h1.contains(c) implies h0.contains(c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert(run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c));
        crate::compose::lemma_moved_at(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
    }
    let d0 = old.slots.dom();
    if slot is Some && new.slots.contains_key(slot->0) && !old.slots.contains_key(slot->0) {
        let c = slot->0;
        lemma_created(old, u, new, c);
        assert(new.slots.dom().subset_of(d0.insert(c)));
        assert(h1.subset_of(h0.insert(c)));
        vstd::set_lib::lemma_len_subset(h1, h0.insert(c));
        if no_token(old, u) {
            assert(p1.subset_of(h1));
            vstd::set_lib::lemma_len_subset(p1, h1);
        } else {
            assert(p1.subset_of(p0));
            vstd::set_lib::lemma_len_subset(p1, p0);
        }
    } else {
        assert(new.slots.dom().subset_of(d0));
        assert(h1.subset_of(h0));
        vstd::set_lib::lemma_len_subset(h1, h0);
        assert(p1.subset_of(p0));
        vstd::set_lib::lemma_len_subset(p1, p0);
    }
    if mem_ok(new) {
        lemma_held(new, h1, 64);
        lemma_held(new, p1, 8);
    }
}

/// `share_ok` of every run whose units and connections are theirs (T1-T5).
pub proof fn lemma_share(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
        forall|c: ConnId| #[trigger] conn_ok(run, c),
    ensures
        share_ok(run, units),
{
    reveal(share_ok);
    assert forall|i: int| 0 <= i < run.len() implies #[trigger] share_at(run, units, i) by {
        lemma_share_to(h, cfg, run, units, i);
    }
}

proof fn lemma_share_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        forall|c: ConnId| #[trigger] conn_ok(run, c),
        0 <= i < run.len(),
    ensures
        share_at(run, units, i),
    decreases i,
{
    if i == 0 {
        assert(run[0].slots.dom() =~= Set::<ConnId>::empty());
        assert(handshakes(run[0]) =~= Set::<ConnId>::empty());
        if mem_ok(run[0]) {
            lemma_held(run[0], Set::empty(), 0);
        }
    } else {
        lemma_share_to(h, cfg, run, units, i - 1);
        assert(unit_ok(run[i - 1], units[i - 1], run[i]));
        lemma_share_step(run, units, i - 1);
    }
}

} // verus!

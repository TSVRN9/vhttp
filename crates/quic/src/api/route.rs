//! `RouteApi`: the table from our connection IDs and the peers' stateless reset tokens to connections, and the routing
//! of an incoming datagram (RFC 9000 §5.2, §10.3; design §9.4). Its view is `quic::route::SpecTable`; its relations
//! are today's `CidTable` ensures over that view (text unchanged). Its implementation (fill QR-*) is the CID trie on
//! `byteq::avl` and the SipHash-keyed token index (§9.4).
// A plain build erases spec code, so imports only the specs use go unused there.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cost::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use crate::codes::MAX_CID_LEN;
use crate::route::*;
use byteq::budget::Budget;

verus! {

/// What `wf` implies of the view, for callers (§9.1 `lemma_wf`): today's `table_wf`.
pub open spec fn route_inv(t: SpecTable) -> bool {
    table_wf(t)
}

/// The empty table `new` builds.
pub open spec fn route_empty() -> SpecTable {
    SpecTable {
        cids: Seq::<(Seq<u8>, ConnId)>::empty(),
        tokens: Seq::<(Seq<u8>, ConnId)>::empty(),
        conns: Seq::<ConnId>::empty(),
    }
}

/// The table's size, the `n` of its cost.
pub open spec fn route_size(t: SpecTable) -> nat {
    t.cids.len() + t.tokens.len() + t.conns.len()
}

/// `apply(c, u)` (today's `CidTable::apply`): `false` (table unchanged) when an added key is already present for any
/// connection, `c` is at its cap (`add_cid`) or a token list is full, or a removed key is not `c`'s.
pub open spec fn route_step_apply(old: SpecTable, new: SpecTable, c: ConnId, u: CidUpdate, ok: bool) -> bool {
    match u {
        CidUpdate::Add(k) => add_cid(old, new, c, k@, ok),
        CidUpdate::Remove(k) => new.conns == old.conns && new.tokens == old.tokens && list_update(
            old.cids,
            new.cids,
            c,
            k@,
            false,
            MAX_TABLE as nat,
            ok,
        ),
        CidUpdate::AddToken(t) => new.conns == old.conns && new.cids == old.cids && list_update(
            old.tokens,
            new.tokens,
            c,
            t@,
            true,
            MAX_TOKENS as nat,
            ok,
        ),
        CidUpdate::RemoveToken(t) => new.conns == old.conns && new.cids == old.cids && list_update(
            old.tokens,
            new.tokens,
            c,
            t@,
            false,
            MAX_TOKENS as nat,
            ok,
        ),
    }
}

/// `remove_conn(c)` (today's `CidTable::remove_conn`): connection `c` and every entry it owns are gone.
pub open spec fn route_step_remove_conn(old: SpecTable, new: SpecTable, c: ConnId) -> bool {
    &&& new.cids == drop_conn(old.cids, c)
    &&& new.tokens == drop_conn(old.tokens, c)
    &&& new.conns == drop_id(old.conns, c)
}

/// `remove_conn`'s cost: each of `c`'s entries is one operation, plus its admission entry. `table_wf` bounds its CIDs
/// by `PER_CONN`; its tokens are bounded only by `MAX_TOKENS` (no per-connection cap), a constant that the factor
/// `MAX_TOKENS / MAX_CONNS + 1` times `x_route_op`'s per-level constant covers.
pub open spec fn x_route_remove(n: nat) -> nat {
    (PER_CONN as nat + (MAX_TOKENS / MAX_CONNS) as nat + 1) * x_route_op(n)
}

pub trait RouteApi: Sized {
    spec fn view(&self) -> SpecTable;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    /// Whether each call keeps its cap of `mem_ask` in the bytes it asks the allocator for (mem-turn-peak). An implementation
    /// whose calls are proved to says `mem_ask::sized()`; `false` claims nothing.
    spec fn capped() -> bool;

    /// The sizes rustc gives the types are all that the caps rest on (`mem_ask::sizes_ok` checks them before start-up).
    proof fn lemma_capped()
        ensures
            crate::api_spec::mem_ask::sized() ==> Self::capped(),
    ;

    /// What callers may use of `wf` (§9.1).
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            route_inv(self.view()),
            self.mem_len() <= route_mem_cap(),
    ;

    /// The empty table, its fixed-capacity trees created at full size (§6.6). `key` keys the reset-token index's SipHash
    /// (§9.4, fill QR-2): the shell draws it from `Io::random` at boot. Correctness holds for every key.
    fn new(key: &[u8; 16], Tracked(b): Tracked<&mut Budget>) -> (r: Self)
        requires
            old(b).n() >= x_route_op(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r.wf(),
            r.view() == route_empty(),
            old(b).n() - final(b).n() <= x_route_op(0),
    ;

    /// Where datagram `d` goes (today's `quic::route::route`; RFC 9000 §5.2.2, §10.3, §14.1, §6).
    fn lookup(&self, d: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Route)
        requires
            self.wf(),
            old(b).n() >= x_route_op(route_size(self.view())),
        ensures
            r@ == route_spec(self.view(), d@),
            old(b).n() - final(b).n() <= x_route_op(route_size(self.view())),
            Self::capped() ==> final(b).asked() <= old(b).asked() + (if r is VersionNegotiation { m_vn() } else { 0 }),
    ;

    /// Applies connection `id`'s update.
    fn apply(&mut self, id: ConnId, u: &CidUpdate, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).wf(),
            old(b).n() >= x_route_op(route_size(old(self).view())),
        ensures
            final(self).wf(),
            route_step_apply(old(self).view(), final(self).view(), id, *u, ok),
            old(b).n() - final(b).n() <= x_route_op(route_size(old(self).view())),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_route_op(),
    ;

    /// Drops connection `id` and every entry it owns.
    fn remove_conn(&mut self, id: ConnId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_route_remove(route_size(old(self).view())),
        ensures
            final(self).wf(),
            route_step_remove_conn(old(self).view(), final(self).view(), id),
            old(b).n() - final(b).n() <= x_route_remove(route_size(old(self).view())),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_route_remove(),
    ;

    /// The connection whose peer reset token is `tail` (through its SipHash under the boot key, a CT root; fill QR-2).
    fn reset_owner(&self, tail: &[u8; 16], Tracked(b): Tracked<&mut Budget>) -> (r: Option<ConnId>)
        requires
            self.wf(),
            old(b).n() >= x_route_op(route_size(self.view())),
        ensures
            r == find_key(self.view().tokens, tail@),
            old(b).n() - final(b).n() <= x_route_op(route_size(self.view())),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Room for one more connection.
    fn has_room(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_route_op(0),
        ensures
            r == table_room(self.view()),
            old(b).n() - final(b).n() <= x_route_op(0),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;
}

/// `apply`'s witness: an `Add` on the empty table succeeds and leaves a well-formed table.
proof fn lemma_sat_route_add(c: ConnId, k: Seq<u8>)
    requires
        k.len() <= MAX_CID_LEN,
    ensures
        ({
            let t = SpecTable { cids: seq![(k, c)], conns: seq![c], ..route_empty() };
            &&& add_cid(route_empty(), t, c, k, true)
            &&& route_inv(t)
        }),
{
    let e = route_empty();
    let t = SpecTable { cids: seq![(k, c)], conns: seq![c], ..route_empty() };
    assert(t.cids.skip(1) =~= Seq::<(Seq<u8>, ConnId)>::empty());
    assert(t.conns.skip(1) =~= Seq::<ConnId>::empty());
    assert(e.cids.push((k, c)) =~= t.cids);
    assert(e.conns.push(c) =~= t.conns);
    assert(find_key(t.cids.skip(1), k) is None);
    assert(keys_unique(t.cids.skip(1)));
    assert(keys_unique(t.cids));
    assert(keys_unique(t.tokens));
    assert(t.cids[0].0 == k);
    assert(keys_short(t.cids));
    assert forall|c2: ConnId| #[trigger] count_of(t.cids, c2) <= PER_CONN && (count_of(t.cids, c2) > 0 ==> member(
        t.conns,
        c2,
    )) by {
        assert(count_of(t.cids.skip(1), c2) == 0);
        if c2 == c {
            assert(member(t.conns, c2));
        }
    }
}

/// `RouteApi`'s satisfiability witness (§7.3): the empty table meets `route_inv`, and each method has an input and a
/// result meeting its ensures (a call may tick nothing, so every cost clause holds with no work).
pub proof fn sat_RouteApi(d: Seq<u8>, c: ConnId, k: Vec<u8>, tail: Seq<u8>)
    requires
        k@.len() <= MAX_CID_LEN,
    ensures
        route_inv(route_empty()),
        // `lookup`: the route of any datagram.
        route_spec(route_empty(), d) == rfc_route(d, route_empty()),
        // `apply`: a first `Add`.
        route_inv(SpecTable { cids: seq![(k@, c)], conns: seq![c], ..route_empty() }),
        route_step_apply(
            route_empty(),
            SpecTable { cids: seq![(k@, c)], conns: seq![c], ..route_empty() },
            c,
            CidUpdate::Add(k),
            true,
        ),
        // `remove_conn`: the empty table stays empty.
        route_step_remove_conn(route_empty(), route_empty(), c),
        // `reset_owner`: no token.
        find_key(route_empty().tokens, tail) is None,
        // `has_room`.
        table_room(route_empty()),
{
    let e = route_empty();
    assert(keys_unique(e.cids));
    assert(keys_unique(e.tokens));
    assert forall|c2: ConnId| #[trigger] count_of(e.cids, c2) <= PER_CONN && (count_of(e.cids, c2) > 0 ==> member(
        e.conns,
        c2,
    )) by {}
    lemma_sat_route_add(c, k@);
    assert(drop_conn(e.cids, c) == e.cids);
    assert(drop_conn(e.tokens, c) == e.tokens);
    assert(drop_id(e.conns, c) == e.conns);
}

} // verus!

//! The reset tokens the route table holds are those its connections registered (docs/areas/cl-recv.md): a datagram that the table takes
//! for a Stateless Reset of connection `c` ends in a token that `c`'s client gave it in a NEW_CONNECTION_ID frame.
//!
//! `tokens_tied` is of a server's view, and `lemma_tokens_tied` has it at every view of a run. The table moves only by a CID poll,
//! whose updates say every change of what the connection registered (`tokens_covered`), and by a dropped slot's removal.
use vstd::prelude::*;

use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::route::{route_step_apply, route_step_remove_conn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::conn::{tokens_changed, tokens_covered};
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::{drop_conn, find_key, keys_unique, lemma_drop_find, reset_of};
#[cfg(verus_keep_ghost)]
use crate::units_g::routes::lemma_find_push;
use quic::route::{CidUpdate, ConnId, SpecRoute, SpecTable, MAX_TOKENS};
#[cfg(verus_keep_ghost)]
use quictls::api::{ids_on, lemma_routed, qs_poll_cids_step, qs_reset_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// `q` has registered the token `t` with the table.
pub open spec fn held_token(q: SpecQuicServer, t: Seq<u8>) -> bool {
    exists|k: [u8; 16]| #[trigger] q.v_conn_spec().cids.tokens_registered.contains(k) && k@ == t
}

/// Each token of the table is one that the connection it names has registered.
#[verifier::opaque]
pub open spec fn tokens_tied(s: SpecServer) -> bool {
    &&& keys_unique(s.route.tokens)
    &&& forall|t: Seq<u8>| (#[trigger] find_key(s.route.tokens, t)) matches Some(c) ==> s.slots.contains_key(c) && held_token(s.slots[c].q, t)
}

/// A datagram that goes to `c` as a Stateless Reset ends in one of its tokens.
pub proof fn lemma_reset_held(s: SpecServer, d: Seq<u8>, c: ConnId)
    requires
        tokens_tied(s),
        reset_of(d, s.route) == Some(c),
    ensures
        d.len() >= 21,
        s.slots.contains_key(c),
        held_token(s.slots[c].q, d.subrange(d.len() - 16, d.len() as int)),
{
    reveal(tokens_tied);
}

// =====================================================================================================================
// A table's keys
// =====================================================================================================================

/// The keys of `s`.
spec fn keys(s: Seq<(Seq<u8>, ConnId)>) -> Set<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Set::empty()
    } else {
        keys(s.skip(1)).insert(s[0].0)
    }
}

/// They are the ones found; and none is twice there exactly when there are as many as entries.
proof fn lemma_keys(s: Seq<(Seq<u8>, ConnId)>)
    ensures
        keys(s).finite(),
        forall|k: Seq<u8>| #[trigger] keys(s).contains(k) <==> find_key(s, k) is Some,
        keys(s).len() <= s.len(),
        keys_unique(s) <==> keys(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_keys(s.skip(1));
    }
}

/// An entry with a new key.
pub proof fn lemma_unique_push(s: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>, c: ConnId)
    requires
        keys_unique(s),
        find_key(s, k) is None,
    ensures
        keys_unique(s.push((k, c))),
{
    let u = s.push((k, c));
    lemma_keys(s);
    lemma_keys(u);
    assert forall|x: Seq<u8>| #[trigger] keys(u).contains(x) <==> keys(s).insert(k).contains(x) by {
        lemma_find_push(s, (k, c), x);
    }
    assert(keys(u) =~= keys(s).insert(k));
}

/// One key taken out, with one entry (`list_update`).
pub proof fn lemma_unique_less(s: Seq<(Seq<u8>, ConnId)>, u: Seq<(Seq<u8>, ConnId)>, k: Seq<u8>)
    requires
        keys_unique(s),
        find_key(s, k) is Some,
        find_key(u, k) is None,
        u.len() + 1 == s.len(),
        forall|x: Seq<u8>| x != k ==> #[trigger] find_key(u, x) == find_key(s, x),
    ensures
        keys_unique(u),
{
    lemma_keys(s);
    lemma_keys(u);
    assert forall|x: Seq<u8>| #[trigger] keys(u).contains(x) <==> keys(s).remove(k).contains(x) by {
        assert(x != k ==> find_key(u, x) == find_key(s, x));
    }
    assert(keys(u) =~= keys(s).remove(k));
}

/// A connection's entries taken out.
pub proof fn lemma_unique_drop(s: Seq<(Seq<u8>, ConnId)>, c: ConnId)
    requires
        keys_unique(s),
    ensures
        keys_unique(drop_conn(s, c)),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_unique_drop(s.skip(1), c);
        if s[0].1 != c {
            let d = seq![s[0]] + drop_conn(s.skip(1), c);
            assert(d[0] == s[0]);
            assert(d.skip(1) =~= drop_conn(s.skip(1), c));
            lemma_drop_find(s.skip(1), c, s[0].0);
        }
    }
}

// =====================================================================================================================
// A CID poll's updates, applied
// =====================================================================================================================

/// `k` was registered before, and none of the first `i` updates took it back.
pub open spec fn still(before: Seq<[u8; 16]>, out: Seq<CidUpdate>, i: int, k: [u8; 16]) -> bool {
    before.contains(k) && forall|j: int| 0 <= j < i ==> #[trigger] out[j] != CidUpdate::RemoveToken(k)
}

/// Update `j` registered `t`.
pub open spec fn added(out: Seq<CidUpdate>, j: int, t: Seq<u8>) -> bool {
    out[j] matches CidUpdate::AddToken(k) && k@ == t
}

/// The table's tokens `u` after the first `i` of the updates `out` of connection `c`, from `u0`: another connection's as before,
/// and `c`'s those still registered or added.
#[verifier::opaque]
pub open spec fn applied(c: ConnId, before: Seq<[u8; 16]>, out: Seq<CidUpdate>, u0: Seq<(Seq<u8>, ConnId)>, u: Seq<(Seq<u8>, ConnId)>, i: int) -> bool {
    &&& keys_unique(u)
    &&& forall|t: Seq<u8>| (#[trigger] find_key(u, t)) matches Some(d) ==> if d != c {
        find_key(u0, t) == Some(d)
    } else {
        (exists|k: [u8; 16]| #[trigger] still(before, out, i, k) && k@ == t) || (exists|j: int| 0 <= j < i && #[trigger] added(out, j, t))
    }
}

/// Update `i`.
proof fn lemma_applied_step(c: ConnId, before: Seq<[u8; 16]>, out: Seq<CidUpdate>, u0: Seq<(Seq<u8>, ConnId)>, a: SpecTable, b: SpecTable, i: int, ok: bool)
    requires
        0 <= i < out.len(),
        applied(c, before, out, u0, a.tokens, i),
        route_step_apply(a, b, c, out[i], ok),
    ensures
        applied(c, before, out, u0, b.tokens, i + 1),
{
    reveal(applied);
    let x = out[i];
    match x {
        CidUpdate::AddToken(k) if ok => lemma_unique_push(a.tokens, k@, c),
        CidUpdate::RemoveToken(k) if ok => lemma_unique_less(a.tokens, b.tokens, k@),
        _ => {},
    }
    assert forall|t: Seq<u8>| (#[trigger] find_key(b.tokens, t)) is Some implies ({
        let d = find_key(b.tokens, t)->0;
        if d != c {
            find_key(u0, t) == Some(d)
        } else {
            (exists|k: [u8; 16]| #[trigger] still(before, out, i + 1, k) && k@ == t) || (exists|j: int| 0 <= j < i + 1 && #[trigger] added(out, j, t))
        }
    }) by {
        let d = find_key(b.tokens, t)->0;
        if let CidUpdate::AddToken(k) = x {
            lemma_find_push(a.tokens, (k@, c), t);
            if find_key(a.tokens, t) is None {
                assert(added(out, i, t));
            }
        }
        if find_key(a.tokens, t) == Some(d) && d == c {
            if exists|k: [u8; 16]| #[trigger] still(before, out, i, k) && k@ == t {
                let k = choose|k: [u8; 16]| #[trigger] still(before, out, i, k) && k@ == t;
                assert(x != CidUpdate::RemoveToken(k));
                assert(still(before, out, i + 1, k));
            } else {
                let j = choose|j: int| 0 <= j < i && #[trigger] added(out, j, t);
                assert(added(out, j, t));
            }
        }
    }
}

pub proof fn lemma_applied(c: ConnId, before: Seq<[u8; 16]>, out: Seq<CidUpdate>, t0: SpecTable, t1: SpecTable, ts: Seq<SpecTable>, oks: Seq<bool>, i: int)
    requires
        route_chain(t0, c, out, t1, ts, oks),
        keys_unique(t0.tokens),
        forall|t: Seq<u8>| #[trigger] find_key(t0.tokens, t) == Some(c) ==> exists|k: [u8; 16]| #[trigger] before.contains(k) && k@ == t,
        0 <= i <= out.len(),
    ensures
        applied(c, before, out, t0.tokens, ts[i].tokens, i),
    decreases i,
{
    if i == 0 {
        reveal(applied);
        assert forall|t: Seq<u8>| #[trigger] find_key(t0.tokens, t) == Some(c) implies exists|k: [u8; 16]| #[trigger] still(before, out, 0, k) && k@ == t by {
            let k = choose|k: [u8; 16]| #[trigger] before.contains(k) && k@ == t;
            assert(still(before, out, 0, k));
        }
    } else {
        lemma_applied(c, before, out, t0, t1, ts, oks, i - 1);
        assert(route_step_apply(ts[i - 1], ts[i - 1 + 1], c, out[i - 1], oks[i - 1]));
        lemma_applied_step(c, before, out, t0.tokens, ts[i - 1], ts[i], i - 1, oks[i - 1]);
    }
}

/// A CID poll of connection `c`, its updates applied.
proof fn lemma_poll_tied(a: SpecQuicServer, b: SpecQuicServer, out: Seq<CidUpdate>, c: ConnId, t0: SpecTable, t1: SpecTable)
    requires
        qs_poll_cids_step(a, b, out),
        route_applied(t0, c, out, t1),
        keys_unique(t0.tokens),
        forall|t: Seq<u8>| #[trigger] find_key(t0.tokens, t) == Some(c) ==> held_token(a, t),
    ensures
        keys_unique(t1.tokens),
        forall|t: Seq<u8>| #[trigger] find_key(t1.tokens, t) == Some(c) ==> held_token(b, t),
        forall|t: Seq<u8>| (#[trigger] find_key(t1.tokens, t)) matches Some(d) ==> d != c ==> find_key(t0.tokens, t) == Some(d),
{
    let (before, after) = (a.v_conn_spec().cids.tokens_registered, b.v_conn_spec().cids.tokens_registered);
    let (ts, oks) = choose|ts: Seq<SpecTable>, oks: Seq<bool>| #[trigger] route_chain(t0, c, out, t1, ts, oks);
    lemma_applied(c, before, out, t0, t1, ts, oks, out.len() as int);
    reveal(applied);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_registered(a.v_conn_spec());
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_registered(b.v_conn_spec());
    assert(out.skip(0) =~= out);
    assert(tokens_changed(out, before, after) && tokens_covered(out, before, after));
    assert forall|t: Seq<u8>| #[trigger] find_key(t1.tokens, t) == Some(c) implies held_token(b, t) by {
        if exists|k: [u8; 16]| #[trigger] still(before, out, out.len() as int, k) && k@ == t {
            let k = choose|k: [u8; 16]| #[trigger] still(before, out, out.len() as int, k) && k@ == t;
            if !after.contains(k) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == k;
                assert(out.contains(CidUpdate::RemoveToken(before[i])));
                let j = choose|j: int| 0 <= j < out.len() && out[j] == CidUpdate::RemoveToken(k);
                assert(out[j] != CidUpdate::RemoveToken(k));
            }
        } else {
            let j = choose|j: int| 0 <= j < out.len() && #[trigger] added(out, j, t);
            assert(after.contains(out[j]->AddToken_0));
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The connection registered no token and took none back, knows the IDs it knew, and gives the table no other.
pub open spec fn table_same(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.v_conn_spec().cids.tokens_registered == a.v_conn_spec().cids.tokens_registered && ids_on(a, b)
}

/// The table stays, every slot does, and each is as the table has it. A slot may come.
#[verifier::opaque]
pub open spec fn table_kept(old: SpecServer, new: SpecServer) -> bool {
    &&& new.route == old.route
    &&& forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> new.slots.contains_key(c) && table_same(old.slots[c].q, new.slots[c].q)
}

/// A unit on slot `c`.
pub proof fn lemma_kept_on(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        new.route == old.route,
        units_frame(old, new, Some(c)),
        old.slots.contains_key(c) ==> new.slots.contains_key(c) && table_same(old.slots[c].q, new.slots[c].q),
    ensures
        table_kept(old, new),
{
    reveal(table_kept);
    reveal(ids_on);
}

/// The tokens.
proof fn lemma_tied_same(old: SpecServer, new: SpecServer)
    requires
        tokens_tied(old),
        table_kept(old, new),
    ensures
        tokens_tied(new),
{
    reveal(tokens_tied);
    reveal(table_kept);
    assert forall|t: Seq<u8>| (#[trigger] find_key(new.route.tokens, t)) is Some implies ({
        let e = find_key(new.route.tokens, t)->0;
        new.slots.contains_key(e) && held_token(new.slots[e].q, t)
    }) by {
        let e = find_key(new.route.tokens, t)->0;
        assert(old.slots.contains_key(e) && held_token(old.slots[e].q, t));
    }
}

/// Every call of the connection but the CID poll.
pub proof fn lemma_table_same(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, rand: Seq<u8>, ev: Seq<AppEvent>,
    prog: (nat, nat, nat), p: Option<PathId>, o: Seq<u8>)
    ensures
        receive_step(a, d, path, now, r, b, ev) ==> table_same(a, b),
        timeout_step(a, now, rand, b, ev) ==> table_same(a, b),
        pump_step(a, now, r, b, ev, prog) ==> table_same(a, b),
        qs_reset_step(a, d, now, b, ev) ==> table_same(a, b),
        transmit_step(a, now, b, p, o) ==> table_same(a, b),
        shell_sent(a, b) ==> table_same(a, b),
{
    lemma_routed(a, b, arbitrary(), d, path, now, r, rand, ev, prog, arbitrary(), p, o);
}

proof fn lemma_table_chain(chain: Seq<SpecQuicServer>, k: int)
    requires
        0 <= k < chain.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] table_same(chain[i], chain[i + 1]),
    ensures
        table_same(chain[0], chain[k]),
    decreases k,
{
    reveal(ids_on);
    if k > 0 {
        lemma_table_chain(chain, k - 1);
        assert(table_same(chain[k - 1], chain[k - 1 + 1]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_kept_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        table_kept(old, new),
{
    if new.slots == old.slots {
        reveal(table_kept);
        reveal(ids_on);
        return;
    }
    let r0 = arbitrary::<Seq<u8>>();
    let g0 = arbitrary::<(nat, nat, nat)>();
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_table_same(old.slots[c].q, new.slots[c].q, d, path, now, rnd, r0, ev, g0, None, r0);
            lemma_kept_on(old, new, c);
        },
        SpecRoute::NewInitial => {
            assert(accepted(old, d, from, now, rnd, new));
            let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                    && units_frame(old, new, Some(c));
            lemma_kept_on(old, new, c);
        },
        SpecRoute::Reset(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_table_same(old.slots[c].q, new.slots[c].q, tail, 0, now, rnd, r0, ev, g0, None, r0);
            lemma_kept_on(old, new, c);
        },
        _ => {},
    }
}

proof fn lemma_kept_transmit(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        table_kept(old, new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    assert(table_same(chain[k], chain[k])) by {
        reveal(ids_on);
    }
    assert forall|i: int| 0 <= i < k + 1 implies #[trigger] table_same(chain[i], chain[i + 1]) by {
        let (p, o) = if i < k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i));
            (Some(paths[i]), new.hist[old.hist.len() + i]->Sent_bytes)
        } else {
            (None, Seq::empty())
        };
        if !(i == k && chain[k + 1] == chain[k]) {
            lemma_table_same(chain[i], chain[i + 1], o, 0, now, arbitrary(), o, arbitrary(), arbitrary(), p, o);
        }
    }
    lemma_table_chain(chain, k + 1);
    lemma_kept_on(old, new, c);
}

/// The shell's own call on a slot, or its removal.
#[verifier::spinoff_prover]
proof fn lemma_tied_slot(old: SpecServer, c: ConnId, new: SpecServer)
    requires
        tokens_tied(old),
        slot_step(old, c, new),
    ensures
        tokens_tied(new),
{
    let (t0, t1) = (old.route.tokens, new.route.tokens);
    if !new.slots.contains_key(c) {
        reveal(tokens_tied);
        lemma_unique_drop(t0, c);
        assert forall|t: Seq<u8>| (#[trigger] find_key(t1, t)) is Some implies ({
            let e = find_key(t1, t)->0;
            new.slots.contains_key(e) && held_token(new.slots[e].q, t)
        }) by {
            lemma_drop_find(t0, c, t);
            let e = find_key(t1, t)->0;
            assert(find_key(t0, t) == Some(e));
            assert(old.slots.contains_key(e) && new.slots[e] == old.slots[e]);
        }
        return;
    }
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route);
        reveal(tokens_tied);
        assert forall|t: Seq<u8>| #[trigger] find_key(t0, t) == Some(c) implies held_token(a, t) by {}
        lemma_poll_tied(a, b, out, c, old.route, new.route);
        assert forall|t: Seq<u8>| (#[trigger] find_key(t1, t)) is Some implies ({
            let e = find_key(t1, t)->0;
            new.slots.contains_key(e) && held_token(new.slots[e].q, t)
        }) by {
            let e = find_key(t1, t)->0;
            if e != c {
                assert(find_key(t0, t) == Some(e));
                assert(old.slots.contains_key(e) && new.slots[e] == old.slots[e]);
            }
        }
    } else {
        lemma_table_same(a, b, arbitrary(), 0, 0, arbitrary(), arbitrary(), arbitrary(), arbitrary(), None, arbitrary());
        lemma_kept_on(old, new, c);
        lemma_tied_same(old, new);
    }
}

/// Every unit but the shell's own calls on a slot leaves the table, and what it is of.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_kept(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_step(old, u, new),
        !(u is Slot),
    ensures
        table_kept(old, new),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_kept_datagram(old, d, from, now, rnd, new),
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev)
                    && units_frame(old, new, Some(c));
            lemma_table_same(old.slots[c].q, new.slots[c].q, arbitrary(), 0, now, rnd, rnd.conn, ev, arbitrary(), None, arbitrary());
            lemma_kept_on(old, new, c);
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog)
                    && units_frame(old, new, Some(c));
            lemma_table_same(old.slots[c].q, new.slots[c].q, arbitrary(), 0, now, rnd, arbitrary(), ev, prog, None, arbitrary());
            lemma_kept_on(old, new, c);
        },
        Unit::Transmit { slot, now } => lemma_kept_transmit(old, slot, now, new),
        Unit::Slot { .. } => {},
        Unit::Part { c, end, now } => {
            lemma_table_part(old.slots[c].q, new.slots[c].q, end, now);
            lemma_kept_on(old, new, c);
        },
        Unit::Told { c, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_table_same(old.slots[c].q, new.slots[c].q, tail, 0, now, arbitrary(), arbitrary(), ev, arbitrary(), None, arbitrary());
            lemma_kept_on(old, new, c);
        },
        Unit::Observe { .. } | Unit::Deferred { .. } | Unit::Dropped { .. } => {
            reveal(table_kept);
            reveal(ids_on);
        },
    }
}

/// A part of the shutdown.
proof fn lemma_table_part(a: SpecQuicServer, b: SpecQuicServer, end: bool, now: u64)
    requires
        part_step(a, end, now, b),
    ensures
        table_same(a, b),
{
    lemma_routed(a, b, arbitrary(), arbitrary(), arbitrary(), now, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary());
}

/// At every view of a run.
pub proof fn lemma_tokens_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        tokens_tied(run[k]),
    decreases k,
{
    if k == 0 {
        reveal(tokens_tied);
    } else {
        lemma_tokens_tied(h, cfg, run, units, k - 1);
        let u = units[k - 1];
        assert(unit_ok(run[k - 1], u, run[k - 1 + 1]));
        if let Unit::Slot { c } = u {
            lemma_tied_slot(run[k - 1], c, run[k]);
        } else {
            lemma_unit_kept(run[k - 1], u, run[k]);
            lemma_tied_same(run[k - 1], run[k]);
        }
    }
}

} // verus!

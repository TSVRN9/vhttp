//! The reset tokens the route table does not hold (docs/areas/cl-recv.md): the converse of `token_table`.
//!
//! The list is never full: each slot registers at most `PEER_CID_CAP` tokens (RFC 9000 §5.1.1), and a poll takes back before it adds. So the
//! table refuses a token for one reason only: another slot's connection has given the same one, against RFC 9000 §10.3.1.
//! `tokens_whole`, of every view of a run: each token that a slot's connection registered leads to that slot, or another slot's gave it too.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use crate::token_table::*;
#[cfg(verus_keep_ghost)]
use crate::units_g::routes::lemma_find_push;
use quic::cid::PEER_CID_CAP;
#[cfg(verus_keep_ghost)]
use quic::api::route::{route_step_apply, route_step_remove_conn};
#[cfg(verus_keep_ghost)]
use quic::conn::{removes_before_adds, tokens_changed, tokens_covered};
#[cfg(verus_keep_ghost)]
use quic::route::{drop_conn, find_key, keys_unique, lemma_drop_find};
use quic::route::{CidUpdate, ConnId, SpecTable, MAX_CONNS, MAX_TOKENS};
#[cfg(verus_keep_ghost)]
use quictls::api::{lemma_routed, qs_poll_cids_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The tokens `q` has registered with the table.
pub open spec fn registered(q: SpecQuicServer) -> Seq<[u8; 16]> {
    q.v_conn_spec().cids.tokens_registered
}

/// Each slot registered no more tokens than a client may have connection IDs in use, and there are no more slots than `MAX_CONNS`.
#[verifier::opaque]
pub open spec fn tokens_few(s: SpecServer) -> bool {
    &&& s.slots.dom().finite() && s.slots.dom().len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> registered(s.slots[c].q).len() <= PEER_CID_CAP
}

/// Slot `d`, not `c`, has registered `t` too.
pub open spec fn also_held(s: SpecServer, d: ConnId, c: ConnId, t: Seq<u8>) -> bool {
    d != c && s.slots.contains_key(d) && held_token(s.slots[d].q, t)
}

/// At a view up to `k` another slot's connection had registered `t`.
pub open spec fn shared_token(run: Seq<SpecServer>, k: int, c: ConnId, t: Seq<u8>) -> bool {
    exists|m: int, d: ConnId| 0 <= m <= k && #[trigger] also_held(run[m], d, c, t)
}

/// Every token that a slot of view `k` has registered leads to the slot, or was another's too.
#[verifier::opaque]
pub open spec fn tokens_whole(run: Seq<SpecServer>, k: int) -> bool {
    forall|c: ConnId, t: Seq<u8>| run[k].slots.contains_key(c) && #[trigger] held_token(run[k].slots[c].q, t)
        ==> find_key(run[k].route.tokens, t) == Some(c) || shared_token(run, k, c, t)
}

// =====================================================================================================================
// The list has room
// =====================================================================================================================

/// The keys `r` has.
spec fn views(r: Seq<[u8; 16]>) -> Set<Seq<u8>> {
    r.map_values(|k: [u8; 16]| k@).to_set()
}

proof fn lemma_views(r: Seq<[u8; 16]>)
    ensures
        views(r).finite(),
        views(r).len() <= r.len(),
        forall|k: [u8; 16]| #[trigger] r.contains(k) ==> views(r).contains(k@),
{
    let m = r.map_values(|k: [u8; 16]| k@);
    m.lemma_cardinality_of_set();
    assert forall|k: [u8; 16]| #[trigger] r.contains(k) implies views(r).contains(k@) by {
        let i = choose|i: int| 0 <= i < r.len() && r[i] == k;
        assert(m[i] == k@);
        assert(m.contains(k@));
    }
}

/// `c`'s entries, all with keys of `a`, are no more than those; and there are the others.
proof fn lemma_part(s: Seq<(Seq<u8>, ConnId)>, c: ConnId, a: Set<Seq<u8>>)
    requires
        keys_unique(s),
        a.finite(),
        forall|t: Seq<u8>| #[trigger] find_key(s, t) == Some(c) ==> a.contains(t),
    ensures
        s.len() <= drop_conn(s, c).len() + a.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let (u, k) = (s.skip(1), s[0].0);
        assert(find_key(u, k) is None);
        if s[0].1 == c {
            assert(find_key(s, k) == Some(c));
            let b = a.remove(k);
            assert forall|t: Seq<u8>| #[trigger] find_key(u, t) == Some(c) implies b.contains(t) by {
                assert(find_key(s, t) == Some(c));
            }
            lemma_part(u, c, b);
        } else {
            assert forall|t: Seq<u8>| #[trigger] find_key(u, t) == Some(c) implies a.contains(t) by {
                assert(find_key(s, t) == Some(c));
            }
            lemma_part(u, c, a);
        }
    }
}

/// Entries of the connections `cs` only, each with at most `PEER_CID_CAP`.
proof fn lemma_all_parts(s: Seq<(Seq<u8>, ConnId)>, cs: Set<ConnId>, of: spec_fn(ConnId) -> Set<Seq<u8>>)
    requires
        keys_unique(s),
        cs.finite(),
        forall|c: ConnId| #[trigger] cs.contains(c) ==> of(c).finite() && of(c).len() <= PEER_CID_CAP,
        forall|t: Seq<u8>| (#[trigger] find_key(s, t)) matches Some(c) ==> cs.contains(c) && of(c).contains(t),
    ensures
        s.len() <= cs.len() * PEER_CID_CAP,
    decreases cs.len(),
{
    if cs.len() == 0 {
        if s.len() > 0 {
            assert(find_key(s, s[0].0) == Some(s[0].1));
            assert(cs.contains(s[0].1));
        }
    } else {
        let c = cs.choose();
        let d = drop_conn(s, c);
        lemma_part(s, c, of(c));
        lemma_unique_drop(s, c);
        assert forall|t: Seq<u8>| (#[trigger] find_key(d, t)) is Some implies ({
            let e = find_key(d, t)->0;
            cs.remove(c).contains(e) && of(e).contains(t)
        }) by {
            lemma_drop_find(s, c, t);
        }
        lemma_all_parts(d, cs.remove(c), of);
        let n = cs.len();
        assert(s.len() <= n * PEER_CID_CAP) by (nonlinear_arith)
            requires
                s.len() <= d.len() + PEER_CID_CAP,
                d.len() <= (n - 1) * PEER_CID_CAP,
                n >= 1,
        ;
    }
}

/// A token more for `c`, which with it has no more than `PEER_CID_CAP`: there is room.
proof fn lemma_room(s: SpecServer, c: ConnId, u: Seq<(Seq<u8>, ConnId)>, after: Seq<[u8; 16]>, k: Seq<u8>)
    requires
        tokens_few(s),
        s.slots.contains_key(c),
        after.len() <= PEER_CID_CAP,
        views(after).contains(k),
        keys_unique(u),
        find_key(u, k) is None,
        forall|t: Seq<u8>| (#[trigger] find_key(u, t)) matches Some(d) ==> if d != c {
            s.slots.contains_key(d) && held_token(s.slots[d].q, t)
        } else {
            views(after).contains(t)
        },
    ensures
        u.len() < MAX_TOKENS,
{
    reveal(tokens_few);
    let of = |d: ConnId| if d == c { views(after).remove(k) } else { views(registered(s.slots[d].q)) };
    let cs = s.slots.dom().remove(c);
    let w = drop_conn(u, c);
    lemma_views(after);
    lemma_part(u, c, of(c));
    lemma_unique_drop(u, c);
    assert forall|d: ConnId| #[trigger] cs.contains(d) implies of(d).finite() && of(d).len() <= PEER_CID_CAP by {
        lemma_views(registered(s.slots[d].q));
    }
    assert forall|t: Seq<u8>| (#[trigger] find_key(w, t)) is Some implies ({
        let e = find_key(w, t)->0;
        cs.contains(e) && of(e).contains(t)
    }) by {
        lemma_drop_find(u, c, t);
        let e = find_key(w, t)->0;
        assert(find_key(u, t) == Some(e) && e != c);
        lemma_views(registered(s.slots[e].q));
    }
    lemma_all_parts(w, cs, of);
    assert(cs.len() <= MAX_CONNS - 1);
    assert(cs.len() * PEER_CID_CAP <= (MAX_CONNS - 1) * PEER_CID_CAP) by (nonlinear_arith)
        requires
            cs.len() <= MAX_CONNS - 1,
    ;
}

// =====================================================================================================================
// A CID poll
// =====================================================================================================================

/// After the first `i` updates `out` of `c`, the table has each token of `after` that `c` had there or that they added, but the ones another
/// connection has.
#[verifier::opaque]
spec fn entered(c: ConnId, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>, out: Seq<CidUpdate>, u0: Seq<(Seq<u8>, ConnId)>, u: Seq<(Seq<u8>, ConnId)>, i: int) -> bool {
    &&& forall|k: [u8; 16]| #[trigger] after.contains(k) && before.contains(k) && find_key(u0, k@) == Some(c) ==> find_key(u, k@) == Some(c)
    &&& forall|j: int| 0 <= j < i && #[trigger] out[j] is AddToken ==> {
        let t = out[j]->AddToken_0@;
        find_key(u, t) == Some(c) || (find_key(u0, t) matches Some(d) && d != c)
    }
}

/// What the table has of `c` after `i` updates is among what `c` has after them all, once the next update adds.
proof fn lemma_mine(c: ConnId, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>, out: Seq<CidUpdate>, u0: Seq<(Seq<u8>, ConnId)>, u: Seq<(Seq<u8>, ConnId)>, i: int, t: Seq<u8>)
    requires
        0 <= i < out.len(),
        out[i] is AddToken,
        applied(c, before, out, u0, u, i),
        tokens_changed(out, before, after),
        tokens_covered(out, before, after),
        removes_before_adds(out),
        find_key(u, t) == Some(c),
    ensures
        views(after).contains(t),
{
    reveal(applied);
    lemma_views(after);
    if exists|k: [u8; 16]| #[trigger] still(before, out, i, k) && k@ == t {
        let k = choose|k: [u8; 16]| #[trigger] still(before, out, i, k) && k@ == t;
        if !after.contains(k) {
            let a = choose|a: int| 0 <= a < before.len() && before[a] == k;
            assert(out.contains(CidUpdate::RemoveToken(before[a])));
            let j = choose|j: int| 0 <= j < out.len() && out[j] == CidUpdate::RemoveToken(k);
            assert(out[j] != CidUpdate::RemoveToken(k) || j >= i);
            assert(out[i] is AddToken && out[j] is RemoveToken);
        }
    } else {
        let j = choose|j: int| 0 <= j < i && #[trigger] added(out, j, t);
        assert(after.contains(out[j]->AddToken_0));
    }
}

proof fn lemma_entered_step(s: SpecServer, c: ConnId, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>, out: Seq<CidUpdate>, a: SpecTable, b: SpecTable, i: int, ok: bool)
    requires
        0 <= i < out.len(),
        tokens_tied(s),
        tokens_few(s),
        s.slots.contains_key(c),
        after.len() <= PEER_CID_CAP,
        applied(c, before, out, s.route.tokens, a.tokens, i),
        entered(c, before, after, out, s.route.tokens, a.tokens, i),
        route_step_apply(a, b, c, out[i], ok),
        tokens_changed(out, before, after),
        tokens_covered(out, before, after),
        removes_before_adds(out),
    ensures
        entered(c, before, after, out, s.route.tokens, b.tokens, i + 1),
{
    let u0 = s.route.tokens;
    reveal(entered);
    match out[i] {
        CidUpdate::AddToken(k) => {
            lemma_views(after);
            assert(after.contains(k) && !before.contains(k));
            if find_key(a.tokens, k@) is None {
                assert(keys_unique(a.tokens)) by {
                    reveal(applied);
                }
                assert forall|t: Seq<u8>| (#[trigger] find_key(a.tokens, t)) is Some implies ({
                    let d = find_key(a.tokens, t)->0;
                    if d != c { s.slots.contains_key(d) && held_token(s.slots[d].q, t) } else { views(after).contains(t) }
                }) by {
                    if find_key(a.tokens, t) == Some(c) {
                        lemma_mine(c, before, after, out, u0, a.tokens, i, t);
                    } else {
                        reveal(applied);
                        reveal(tokens_tied);
                        assert(find_key(u0, t) == find_key(a.tokens, t));
                    }
                }
                lemma_room(s, c, a.tokens, after, k@);
                assert(ok);
            } else if find_key(a.tokens, k@) != Some(c) {
                reveal(applied);
            }
            assert forall|t: Seq<u8>| find_key(a.tokens, t) is Some implies #[trigger] find_key(b.tokens, t) == find_key(a.tokens, t) by {
                lemma_find_push(a.tokens, (k@, c), t);
            }
            lemma_find_push(a.tokens, (k@, c), k@);
        },
        CidUpdate::RemoveToken(k) => {
            assert(before.contains(k) && !after.contains(k));
            assert forall|x: [u8; 16]| #[trigger] after.contains(x) implies x@ != k@ by {
                if x@ == k@ {
                    assert(x =~= k);
                }
            }
            assert forall|j: int| 0 <= j < i implies !(#[trigger] out[j] is AddToken) by {}
        },
        _ => {},
    }
}

proof fn lemma_entered(s: SpecServer, c: ConnId, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>, out: Seq<CidUpdate>, t1: SpecTable, ts: Seq<SpecTable>, oks: Seq<bool>, i: int)
    requires
        tokens_tied(s),
        tokens_few(s),
        s.slots.contains_key(c),
        after.len() <= PEER_CID_CAP,
        route_chain(s.route, c, out, t1, ts, oks),
        forall|t: Seq<u8>| #[trigger] find_key(s.route.tokens, t) == Some(c) ==> exists|k: [u8; 16]| #[trigger] before.contains(k) && k@ == t,
        tokens_changed(out, before, after),
        tokens_covered(out, before, after),
        removes_before_adds(out),
        0 <= i <= out.len(),
    ensures
        entered(c, before, after, out, s.route.tokens, ts[i].tokens, i),
    decreases i,
{
    if i == 0 {
        reveal(entered);
    } else {
        lemma_entered(s, c, before, after, out, t1, ts, oks, i - 1);
        assert(keys_unique(s.route.tokens)) by {
            reveal(tokens_tied);
        }
        lemma_applied(c, before, out, s.route, t1, ts, oks, i - 1);
        assert(route_step_apply(ts[i - 1], ts[i - 1 + 1], c, out[i - 1], oks[i - 1]));
        lemma_entered_step(s, c, before, after, out, ts[i - 1], ts[i], i - 1, oks[i - 1]);
    }
}

/// A CID poll of slot `c`: what it has registered since leads to it, if it did before or is new, unless another slot has it.
proof fn lemma_poll_whole(old: SpecServer, c: ConnId, b: SpecQuicServer, out: Seq<CidUpdate>, t1: SpecTable, t: Seq<u8>) -> (d: ConnId)
    requires
        tokens_tied(old),
        tokens_few(old),
        old.slots.contains_key(c),
        qs_poll_cids_step(old.slots[c].q, b, out),
        route_applied(old.route, c, out, t1),
        held_token(b, t),
    ensures
        registered(b).len() <= PEER_CID_CAP,
        find_key(t1.tokens, t) == Some(c) || also_held(old, d, c, t) || (held_token(old.slots[c].q, t) && find_key(old.route.tokens, t) != Some(c)),
{
    let a = old.slots[c].q;
    let (before, after) = (registered(a), registered(b));
    let (ts, oks) = choose|ts: Seq<SpecTable>, oks: Seq<bool>| #[trigger] route_chain(old.route, c, out, t1, ts, oks);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_registered(a.v_conn_spec());
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_registered(b.v_conn_spec());
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(b.v_conn_spec());
    assert(out.skip(0) =~= out);
    assert forall|x: Seq<u8>| #[trigger] find_key(old.route.tokens, x) == Some(c) implies exists|k: [u8; 16]| #[trigger] before.contains(k) && k@ == x by {
        reveal(tokens_tied);
    }
    lemma_entered(old, c, before, after, out, t1, ts, oks, out.len() as int);
    reveal(entered);
    let k = choose|k: [u8; 16]| #[trigger] after.contains(k) && k@ == t;
    if before.contains(k) {
        return c;
    }
    let i = choose|i: int| 0 <= i < after.len() && after[i] == k;
    assert(out.contains(CidUpdate::AddToken(after[i])));
    let j = choose|j: int| 0 <= j < out.len() && out[j] == CidUpdate::AddToken(k);
    assert(out[j] is AddToken);
    if let Some(d) = find_key(old.route.tokens, t) {
        reveal(tokens_tied);
        d
    } else {
        c
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// What a unit that polls nothing leaves: each slot there before as `table_same` has it, and one that is new registered nothing.
#[verifier::opaque]
spec fn none_more(old: SpecServer, new: SpecServer) -> bool {
    &&& table_kept(old, new)
    &&& forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) ==> registered(new.slots[c].q).len() == 0
}

#[verifier::spinoff_prover]
proof fn lemma_unit_none_more(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        !(u is Slot),
    ensures
        none_more(old, new),
{
    reveal(none_more);
    lemma_unit_kept(old, u, new);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) implies registered(new.slots[c].q).len() == 0 by {
        let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        let q = new.slots[c].q;
        lemma_routed(q, q, arbitrary(), d, 0, now, r, arbitrary(), ev, arbitrary(), tp, arbitrary(), arbitrary());
    }
}

/// `tokens_whole` past one step in which slot `c`'s token `t` is as it was.
proof fn lemma_shared_on(run: Seq<SpecServer>, k: int, c: ConnId, t: Seq<u8>)
    requires
        0 <= k,
        shared_token(run, k, c, t),
    ensures
        shared_token(run, k + 1, c, t),
{
    let (m, d) = choose|m: int, d: ConnId| 0 <= m <= k && #[trigger] also_held(run[m], d, c, t);
    assert(also_held(run[m], d, c, t));
}

proof fn lemma_whole_kept(run: Seq<SpecServer>, k: int)
    requires
        0 <= k,
        tokens_whole(run, k),
        none_more(run[k], run[k + 1]),
    ensures
        tokens_whole(run, k + 1),
{
    let (old, new) = (run[k], run[k + 1]);
    reveal(tokens_whole);
    reveal(none_more);
    reveal(table_kept);
    assert forall|c: ConnId, t: Seq<u8>| new.slots.contains_key(c) && #[trigger] held_token(new.slots[c].q, t)
        implies find_key(new.route.tokens, t) == Some(c) || shared_token(run, k + 1, c, t) by {
        assert(old.slots.contains_key(c));
        assert(held_token(old.slots[c].q, t));
        if shared_token(run, k, c, t) {
            lemma_shared_on(run, k, c, t);
        }
    }
}

/// The shell's own call on slot `c`, or its removal.
#[verifier::spinoff_prover]
proof fn lemma_whole_slot(run: Seq<SpecServer>, k: int, c: ConnId)
    requires
        0 <= k,
        tokens_whole(run, k),
        tokens_tied(run[k]),
        tokens_few(run[k]),
        slot_step(run[k], c, run[k + 1]),
    ensures
        tokens_whole(run, k + 1),
        forall|d: ConnId| #[trigger] run[k + 1].slots.contains_key(d) ==> run[k].slots.contains_key(d) && registered(run[k + 1].slots[d].q).len() <= PEER_CID_CAP,
{
    let (old, new) = (run[k], run[k + 1]);
    let (t0, t1) = (old.route.tokens, new.route.tokens);
    assert forall|d: ConnId| #[trigger] new.slots.contains_key(d) implies old.slots.contains_key(d) && (d != c ==> registered(new.slots[d].q).len() <= PEER_CID_CAP) by {
        reveal(tokens_few);
    }
    if !new.slots.contains_key(c) {
        reveal(tokens_whole);
        assert forall|d: ConnId, t: Seq<u8>| new.slots.contains_key(d) && #[trigger] held_token(new.slots[d].q, t)
            implies find_key(t1, t) == Some(d) || shared_token(run, k + 1, d, t) by {
            assert(d != c && held_token(old.slots[d].q, t));
            assert(keys_unique(t0)) by {
                reveal(tokens_tied);
            }
            lemma_drop_find(t0, c, t);
            if shared_token(run, k, d, t) {
                lemma_shared_on(run, k, d, t);
            }
        }
        return;
    }
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route);
        lemma_whole_poll(run, k, c, out);
    } else {
        lemma_table_same(a, b, arbitrary(), 0, 0, arbitrary(), arbitrary(), arbitrary(), arbitrary(), None, arbitrary());
        lemma_kept_on(old, new, c);
        assert(none_more(old, new)) by {
            reveal(none_more);
        }
        lemma_whole_kept(run, k);
        reveal(tokens_few);
    }
}

/// The poll.
proof fn lemma_whole_poll(run: Seq<SpecServer>, k: int, c: ConnId, out: Seq<CidUpdate>)
    requires
        0 <= k,
        tokens_whole(run, k),
        tokens_tied(run[k]),
        tokens_few(run[k]),
        units_frame(run[k], run[k + 1], Some(c)),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        qs_poll_cids_step(run[k].slots[c].q, run[k + 1].slots[c].q, out),
        route_applied(run[k].route, c, out, run[k + 1].route),
    ensures
        tokens_whole(run, k + 1),
        registered(run[k + 1].slots[c].q).len() <= PEER_CID_CAP,
{
    let (old, new) = (run[k], run[k + 1]);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(b.v_conn_spec());
    reveal(tokens_whole);
    assert forall|d: ConnId, t: Seq<u8>| new.slots.contains_key(d) && #[trigger] held_token(new.slots[d].q, t)
        implies find_key(new.route.tokens, t) == Some(d) || shared_token(run, k + 1, d, t) by {
        if d == c {
            let e = lemma_poll_whole(old, c, b, out, new.route, t);
            if also_held(old, e, c, t) {
                assert(also_held(run[k], e, c, t));
                assert(shared_token(run, k + 1, c, t));
            } else if find_key(new.route.tokens, t) != Some(c) {
                assert(held_token(old.slots[c].q, t));
                lemma_shared_on(run, k, c, t);
            }
        } else {
            assert(old.slots.contains_key(d) && held_token(old.slots[d].q, t));
            if shared_token(run, k, d, t) {
                lemma_shared_on(run, k, d, t);
            } else {
                assert(find_key(old.route.tokens, t) == Some(d));
                lemma_poll_other(old, c, b, out, new.route, d, t);
            }
        }
    }
}

/// Another slot's entry stays.
proof fn lemma_poll_other(old: SpecServer, c: ConnId, b: SpecQuicServer, out: Seq<CidUpdate>, t1: SpecTable, d: ConnId, t: Seq<u8>)
    requires
        route_applied(old.route, c, out, t1),
        d != c,
        find_key(old.route.tokens, t) == Some(d),
    ensures
        find_key(t1.tokens, t) == Some(d),
{
    let (ts, oks) = choose|ts: Seq<SpecTable>, oks: Seq<bool>| #[trigger] route_chain(old.route, c, out, t1, ts, oks);
    lemma_other_stays(old.route, c, out, t1, ts, oks, d, t, out.len() as int);
}

proof fn lemma_other_stays(t0: SpecTable, c: ConnId, out: Seq<CidUpdate>, t1: SpecTable, ts: Seq<SpecTable>, oks: Seq<bool>, d: ConnId, t: Seq<u8>, i: int)
    requires
        route_chain(t0, c, out, t1, ts, oks),
        d != c,
        find_key(t0.tokens, t) == Some(d),
        0 <= i <= out.len(),
    ensures
        find_key(ts[i].tokens, t) == Some(d),
    decreases i,
{
    if i > 0 {
        lemma_other_stays(t0, c, out, t1, ts, oks, d, t, i - 1);
        assert(route_step_apply(ts[i - 1], ts[i - 1 + 1], c, out[i - 1], oks[i - 1]));
        if let CidUpdate::AddToken(k) = out[i - 1] {
            lemma_find_push(ts[i - 1].tokens, (k@, c), t);
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

proof fn lemma_few_kept(old: SpecServer, new: SpecServer)
    requires
        tokens_few(old),
        none_more(old, new),
        new.slots.dom().finite(),
        new.slots.dom().len() <= MAX_CONNS,
    ensures
        tokens_few(new),
{
    reveal(tokens_few);
    reveal(none_more);
    reveal(table_kept);
}

/// At every view of a run.
pub proof fn lemma_tokens_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        tokens_whole(run, k),
        tokens_few(run[k]),
    decreases k,
{
    if k == 0 {
        reveal(tokens_whole);
        reveal(tokens_few);
    } else {
        let i = k - 1;
        lemma_tokens_whole(h, cfg, run, units, i);
        lemma_tokens_tied(h, cfg, run, units, i);
        let u = units[i];
        assert(unit_ok(run[i], u, run[i + 1]));
        if let Unit::Slot { c } = u {
            lemma_whole_slot(run, i, c);
            reveal(tokens_few);
            assert(run[i + 1].slots.dom().subset_of(run[i].slots.dom()));
            vstd::set_lib::lemma_len_subset(run[i + 1].slots.dom(), run[i].slots.dom());
        } else {
            lemma_unit_none_more(run[i], u, run[i + 1]);
            lemma_whole_kept(run, i);
            lemma_few_kept(run[i], run[i + 1]);
        }
    }
}

} // verus!

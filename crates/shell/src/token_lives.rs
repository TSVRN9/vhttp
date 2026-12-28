//! The reset tokens of the route table, in the words of the lives (docs/areas/cl-recv.md). At every view of a run each token that a connection has
//! registered is one that its client gave, in a NEW_CONNECTION_ID frame of a packet its life opened; and the table leads it to that connection, or the
//! client of another life gave the same one, against RFC 9000 §10.3.1. By induction over `tokens_room::tokens_led`, which says it of one unit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::{life_like, lemma_view_told};
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::token_table::*;
use crate::tokens_room::*;
use crate::wrote::*;
use quic::route::{find_key, ConnId};
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::rfc_tokens::has_token;

verus! {

/// Act `n` of `l` opened a packet whose frame `f` gave the client's token `t`.
pub open spec fn gave_at(l: Life, t: Seq<u8>, n: int, f: int) -> bool {
    0 <= n < l.acts.len() && (l.acts[n] matches Act::Opened { p, .. } && 0 <= f < p.frames.len() && has_token(p.frames[f], t))
}

/// The client of `l` gave the token `t`.
pub open spec fn gave_token(l: Life, t: Seq<u8>) -> bool {
    exists|n: int, f: int| #[trigger] gave_at(l, t, n, f)
}

/// The client of a life other than `j` gave `t`.
pub open spec fn given_twice(ls: Seq<Life>, j: int, t: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < ls.len() && i != j && #[trigger] gave_token(ls[i], t)
}

/// Each token registered was given, and leads to its connection or was given twice.
#[verifier::opaque]
pub open spec fn tokens_given(s: SpecServer, w: World) -> bool {
    forall|c: ConnId, t: Seq<u8>| s.slots.contains_key(c) && #[trigger] held_token(s.slots[c].q, t) ==> {
        &&& gave_token(w.ls[w.who[c]], t)
        &&& find_key(s.route.tokens, t) == Some(c) || given_twice(w.ls, w.who[c], t)
    }
}

pub proof fn lemma_gave_grows(l: Life, m: Life, t: Seq<u8>)
    requires
        l.acts.is_prefix_of(m.acts),
        gave_token(l, t),
    ensures
        gave_token(m, t),
{
    let (n, f) = choose|n: int, f: int| #[trigger] gave_at(l, t, n, f);
    assert(m.acts.take(l.acts.len() as int)[n] == l.acts[n]);
    assert(gave_at(m, t, n, f));
}

pub proof fn lemma_twice_grows(a: Seq<Life>, b: Seq<Life>, j: int, t: Seq<u8>)
    requires
        grows(a, b),
        given_twice(a, j, t),
    ensures
        given_twice(b, j, t),
{
    let i = choose|i: int| 0 <= i < a.len() && i != j && #[trigger] gave_token(a[i], t);
    assert(life_grows(a[i], b[i]));
    lemma_gave_grows(a[i], b[i], t);
}

/// The connection's log has the packet, so the life has the act.
#[verifier::spinoff_prover]
proof fn lemma_told_gave(h: Seq<Ev>, s: SpecServer, l: Life, q: SpecQuicServer, t: Seq<u8>)
    requires
        life_like(h, s, l, q),
        quic::rfc_tokens::registered_told(q.h3s.conn),
        held_token(q, t),
    ensures
        gave_token(l, t),
{
    let k = choose|k: [u8; 16]| #[trigger] q.v_conn_spec().cids.tokens_registered.contains(k) && k@ == t;
    assert(q.h3s.conn.cids.tokens_registered.contains(k));
    reveal(life_like);
    quictls::drawn::lemma_told_given(q, k);
    let x = crate::answers::lemma_token_act(h, s.cfg.chains, l, q.log, t);
    assert(gave_at(l, t, x.0, x.1));
}

/// One token, one unit on.
#[verifier::spinoff_prover]
proof fn lemma_given_one(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, t: Seq<u8>)
    requires
        tokens_given(old, w),
        tokens_led(old, new),
        world_ok(old, w),
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        new.slots.contains_key(c),
        held_token(new.slots[c].q, t),
        !held_token(old.slots[c].q, t) ==> gave_token(w2.ls[w2.who[c]], t),
    ensures
        gave_token(w2.ls[w2.who[c]], t),
        find_key(new.route.tokens, t) == Some(c) || given_twice(w2.ls, w2.who[c], t),
{
    reveal(tokens_led);
    reveal(tokens_given);
    assert(old.slots.contains_key(c));
    assert(w.who.dom().contains(c) && w2.who.dom().contains(c));
    let j = w2.who[c];
    assert(w.who.contains_key(c) && w.who[c] == j);
    assert(life_grows(w.ls[j], w2.ls[j]));
    if held_token(old.slots[c].q, t) {
        lemma_gave_grows(w.ls[j], w2.ls[j], t);
    }
    if find_key(new.route.tokens, t) != Some(c) {
        assert(was_out(old, c, t));
        if held_token(old.slots[c].q, t) && find_key(old.route.tokens, t) != Some(c) {
        } else {
            let d = choose|d: ConnId| #[trigger] also_held(old, d, c, t);
            assert(w.who.dom().contains(d));
            assert(w.who[d] != j);
            assert(gave_token(w.ls[w.who[d]], t));
        }
        lemma_twice_grows(w.ls, w2.ls, j, t);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_given_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        tokens_given(run[k], led_of(run, units, k).0),
    ensures
        tokens_given(run[k + 1], led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    let (old, new, w, w2) = (run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    lemma_tokens_led(h, cfg, run, units, k);
    assert forall|c: ConnId, t: Seq<u8>| new.slots.contains_key(c) && #[trigger] held_token(new.slots[c].q, t) implies gave_token(w2.ls[w2.who[c]], t) && (find_key(
        new.route.tokens, t) == Some(c) || given_twice(w2.ls, w2.who[c], t)) by {
        if !held_token(old.slots[c].q, t) {
            assert(quic::rfc_tokens::registered_told(new.slots[c].q.h3s.conn)) by {
                reveal(tokens_led);
            }
            assert(w2.who.dom().contains(c));
            lemma_view_told(h, cfg, run, units, k + 1, c);
            lemma_told_gave(h, new, w2.ls[w2.who[c]], new.slots[c].q, t);
        }
        lemma_given_one(old, new, w, w2, c, t);
    }
    reveal(tokens_given);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_tokens_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        tokens_given(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    if k > 0 {
        lemma_tokens_given(h, cfg, run, units, k - 1);
        lemma_given_unit(h, cfg, run, units, k - 1);
    } else {
        reveal(tokens_given);
        reveal(run_ok);
    }
}

} // verus!

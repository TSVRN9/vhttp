//! What of `received_ok`'s clause on the client's Stateless Reset (`reset_seen`, RFC 9000 §10.3.1) is not proved: `reset_out::all_resets_heard` and
//! `own_reset::all_own_resets_heard` say it of the server's own lives but for the datagrams of `reset_corner`, and here that is brought to the lives with loss recovery's acts and to the
//! master's own words. `assembly::unproved` asks for `reset_seen` of the corners alone (carryover cl-reset-corners).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_recv::*;
use crate::blind_rest::*;
use crate::client_reset::acts_reset;
use crate::master::*;
use crate::own_reset::*;
use crate::heard_out::brought;
use crate::packets_left::{lemma_had_in_turn, lemma_room};
use crate::lives::ticks_ok;
use crate::reset_out::*;
use crate::strip::*;
use crate::theorem::*;

verus! {

/// Where nothing is proved of a Stateless Reset for life `j` in `h[at]`: the datagram's first bytes name a connection there, but not life `j` alone, or a key
/// of the life makes an error of one of its packets, or opens one as a 1-RTT packet of a number not opened under those keys before (`own_errless`),
/// or another life was given
/// the token too (the client's fault, §10.3.1), or by the time the datagram came (`had_by`) the token was of no ID in use that its client gave
/// without contradiction (§19.15): retired since the turn's clock read, or contradicted. A connection that was over is no corner: `reset_seen`
/// lets it off (`over_by`).
pub open spec fn reset_corner(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int) -> bool {
    !(names_nobody(h, ls, at) || own_errless(h, cfg, ls, at, j)) || given_elsewhere(h, ls, at, j) || exists|m: int| #[trigger] there_by(h, ls[j], at, m)
        && had_by(ls[j], at, m) && !token_alone(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at]))
}

pub proof fn lemma_clock_next(h: Seq<Ev>, at: int)
    ensures
        next_clock(h, at) > at,
    decreases h.len() - at,
{
    if !(at + 1 >= h.len() || h[at + 1] is Clock) {
        lemma_clock_next(h, at + 1);
    }
}

pub proof fn lemma_clock_before(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        0 <= tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_clock_before(h, at - 1);
    }
}

/// The last clock read is no earlier than any.
proof fn lemma_last_read(a: Seq<Act>, n: int, t: int)
    requires
        0 <= n < a.len(),
        a[n] == (Act::Tick { at: t }),
        forall|i: int, j: int| 0 <= i < j < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick { at: b } ==> at < b)),
    ensures
        last_tick(a) matches Some(b) && t <= b,
    decreases a.len(),
{
    if !(a.last() is Tick) {
        let b = a.drop_last();
        assert(b[n] == a[n]);
        assert forall|i: int, j: int| 0 <= i < j < b.len() implies ((#[trigger] b[i]) matches Act::Tick { at } ==> ((#[trigger] b[j]) matches Act::Tick { at: c }
            ==> at < c)) by {
            assert(b[i] == a[i] && b[j] == a[j]);
        }
        lemma_last_read(b, n, t);
    } else if n < a.len() - 1 {
        assert(a[n] is Tick && a[a.len() - 1] is Tick);
    }
}

/// A `Reset` by `h[at]` is among the acts of that datagram's turn, and ends the connection.
#[verifier::spinoff_prover]
proof fn lemma_reset_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, e: int)
    requires
        life_timed(h, l),
        acts_reset(h, l),
        0 <= at,
        0 <= e < l.acts.len(),
        l.acts[e] == (Act::Reset { at }),
    ensures
        ending(h, cfg, l, in_turn(h, l, at)),
{
    let (b, t) = (in_turn(h, l, at), next_clock(h, at));
    assert(b == l.acts || e < b.len() && b == l.acts.take(b.len() as int)) by {
        if until_tick(l, t) is Some {
            let n = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
            if n < e {
                let a = l.acts.take(e);
                assert(this_turns(h, a, at)) by {
                    reveal(acts_reset);
                }
                assert(a[n] == l.acts[n]);
                assert forall|i: int, j: int| 0 <= i < j < a.len() implies ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches
                    Act::Tick { at: c } ==> at < c)) by {
                    assert(a[i] == l.acts[i] && a[j] == l.acts[j]);
                }
                lemma_last_read(a, n, t);
                lemma_clock_next(h, at);
                lemma_clock_before(h, at);
            }
        }
    }
    assert(b[e] is Reset);
    assert(was_reset(b));
}

/// A life that was over when the datagram came is so with loss recovery's acts, among those of the turn.
#[verifier::spinoff_prover]
proof fn lemma_was_over_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, n: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        had_by(l, at, n),
        was_over(h, cfg, l, n, at),
    ensures
        over_by(h, cfg, m, in_turn(h, m, at), at),
{
    let e = crate::tokens_here::lemma_blind_given(h, cfg, l, m, at, n);
    lemma_had_in_turn(h, m, at, at, e);
    reveal(over_by);
}

/// One life: outside the corners the datagram ended it, or it was over, by the acts with loss recovery's too.
#[verifier::spinoff_prover]
proof fn lemma_one_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, m: Life, at: int, j: int)
    requires
        same_life(ls[j], m),
        life_timed(h, ls[j]),
        life_timed(h, m),
        acts_reset(h, m),
        0 <= at,
        reset_heard(h, cfg, ls[j], at),
        until_tick(m, tick_of(h, at)) is Some && !gone_by(m, at),
        !reset_corner(h, cfg, ls, at, j),
    ensures
        over_by(h, cfg, m, in_turn(h, m, at), at) || ending(h, cfg, m, in_turn(h, m, at)),
{
    let l = ls[j];
    lemma_blind_until(l, m, tick_of(h, at));
    lemma_blind_ends(h, l, m);
    reveal(reset_heard);
    let n = choose|n: int| #[trigger]
        there_by(h, l, at, n) && had_by(l, at, n) && (was_over(h, cfg, l, n, at) || !token_alone(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at]))
            || reset_then(l, n, at));
    if was_over(h, cfg, l, n, at) {
        lemma_was_over_by(h, cfg, l, m, at, n);
    } else {
        assert(crate::reset_out::reset_then(l, n, at));
        assert(0 <= n) by {
            assert(there_by(h, l, at, n));
        }
        lemma_reset_in(h, cfg, l, m, at, n);
    }
}

/// The same where the life can decrypt no packet of the datagram: it takes datagrams from where this one came, so that is no way out.
#[verifier::spinoff_prover]
proof fn lemma_own_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, m: Life, at: int, j: int)
    requires
        same_life(ls[j], m),
        ticks_ok(h, ls[j]),
        life_timed(h, ls[j]),
        life_timed(h, m),
        acts_reset(h, m),
        0 <= at,
        own_heard(h, cfg, ls[j], at),
        until_tick(m, tick_of(h, at)) is Some && !gone_by(m, at),
        takes_from(h, until_tick(m, tick_of(h, at))->0, ev_peer(h[at])),
        !reset_corner(h, cfg, ls, at, j),
    ensures
        over_by(h, cfg, m, in_turn(h, m, at), at) || ending(h, cfg, m, in_turn(h, m, at)),
{
    let l = ls[j];
    lemma_blind_until(l, m, tick_of(h, at));
    lemma_blind_ends(h, l, m);
    reveal(own_heard);
    let n = choose|n: int| #[trigger]
        there_by(h, l, at, n) && had_by(l, at, n) && (was_over(h, cfg, l, n, at) || (!takes_from(h, l.acts.take(n), ev_peer(h[at])) && exists|e: int| #[trigger]
        brought(h, l, at, n, e)) || !token_alone(h, l.acts.take(n), ev_data(h[at]), ev_peer(h[at])) || reset_then(l, n, at));
    if !takes_from(h, l.acts.take(n), ev_peer(h[at])) && exists|e: int| #[trigger] brought(h, l, at, n, e) {
        let e = choose|e: int| #[trigger] brought(h, l, at, n, e);
        lemma_room(h, l, m, at, n, e);
        assert(false);
    }
    if was_over(h, cfg, l, n, at) {
        lemma_was_over_by(h, cfg, l, m, at, n);
    } else {
        lemma_reset_in(h, cfg, l, m, at, n);
    }
}

/// A `Reset` of the life is one of the life with loss recovery's acts, and ends it.
#[verifier::spinoff_prover]
proof fn lemma_reset_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, n: int)
    requires
        same_life(l, m),
        life_timed(h, m),
        acts_reset(h, m),
        0 <= at,
        0 <= n,
        reset_then(l, n, at),
    ensures
        ending(h, cfg, m, in_turn(h, m, at)),
{
    let e = choose|e: int| n <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Reset { at });
    assert(strip(l.acts) == strip(m.acts)) by {
        reveal(same_life);
    }
    let k = lemma_act_in(l.acts, m.acts, e);
    lemma_reset_ends(h, cfg, m, at, k);
}

/// A packet that a life opened, it opened with loss recovery's acts among its own.
#[verifier::spinoff_prover]
proof fn lemma_same_opened(ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        opened_by_one(ls, at),
    ensures
        opened_by_one(ms, at),
{
    let (j, i) = choose|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && (ls[j].acts[i] matches Act::Opened { at: n, .. }
        && n == at);
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(strip(ls[j].acts) == strip(ms[j].acts)) by {
        reveal(same_life);
    }
    let k = lemma_act_in(ls[j].acts, ms[j].acts, i);
    assert(blank(ms[j].acts[k]) == blank(ls[j].acts[i]));
    assert(ms[j].acts[k] matches Act::Opened { at: n, .. } && n == at);
}

/// **`reset_seen` of every life but in the corners**: `ms` are the lives `ls` with loss recovery's acts among them.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        all_resets_heard(h, cfg, ls),
        all_own_resets_heard(h, cfg, ls),
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]) && acts_reset(h, ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < ms.len(),
        !unlucky_turn(h, ms, at),
        until_tick(ms[j], tick_of(h, at)) is Some && !gone_by(ms[j], at),
        takes_from(h, until_tick(ms[j], tick_of(h, at))->0, ev_peer(h[at])),
        ticks_ok(h, ls[j]),
        !reset_corner(h, cfg, ls, at, j),
    ensures
        opened_by_one(ms, at) || forall|a: Seq<Act>| #[trigger] reset_seen(h, cfg, ms[j], a, in_turn(h, ms[j], at), at),
{
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    if unlucky_turn(h, ls, at) {
        let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
        lemma_same_unlucky(h, ls, ms, r);
    }
    if names_nobody(h, ls, at) {
        assert(reset_heard(h, cfg, ls[j], at)) by {
            reveal(all_resets_heard);
            assert(h[at] is Recv && ls[j] == ls[j]);
        }
        lemma_one_heard(h, cfg, ls, ms[j], at, j);
    } else {
        assert(own_heard(h, cfg, ls[j], at) || opened_by_one(ls, at)) by {
            reveal(all_own_resets_heard);
            assert(h[at] is Recv && ls[j] == ls[j]);
        }
        if own_heard(h, cfg, ls[j], at) {
            lemma_own_met(h, cfg, ls, ms[j], at, j);
        } else {
            lemma_same_opened(ls, ms, at);
        }
    }
}

} // verus!

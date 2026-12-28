//! What of `received_ok`'s clause on the client's Stateless Reset (`reset_seen`, RFC 9000 §10.3.1) is not proved: `reset_out::all_resets_heard` says it of
//! the server's own lives but for the datagrams of `reset_corner`, and here that is brought to the lives with loss recovery's acts and to the
//! master's own words. `assembly::unproved` asks for `reset_seen` of the corners alone (carryover cl-reset-corners).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_recv::*;
use crate::blind_rest::*;
use crate::blind_gone::lemma_starts_take;
use crate::blind_timely::lemma_blind_ending;
use crate::client_reset::acts_reset;
use crate::master::*;
use crate::received::at_read;
use crate::reset_out::*;
use crate::strip::*;
use crate::theorem::*;

verus! {

/// Where nothing is proved of a Stateless Reset for life `j` in `h[at]`: the datagram's first bytes name a connection there, or another life was given
/// the token too (the client's fault, §10.3.1), or the life was over when it came and by the end of that turn still is not `ending` (no close sent or
/// taken, nothing that had to end it, no count used up).
pub open spec fn reset_corner(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int) -> bool {
    !names_nobody(h, ls, at) || given_elsewhere(h, ls, at, j) || exists|m: int| #[trigger] there_by(h, ls[j], at, m) && was_over(h, cfg, ls[j], m, at)
        && !ending(h, cfg, ls[j], in_turn(h, ls[j], at))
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

/// The acts by the turn's end are the same but for loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_turn_alike(h: Seq<Ev>, l: Life, m: Life, at: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
    ensures
        alike(l, m, in_turn(h, l, at), in_turn(h, m, at)),
{
    let t = next_clock(h, at);
    lemma_blind_until(l, m, t);
    reveal(same_life);
    lemma_strip_len(l.acts);
    if until_tick(m, t) is Some {
        let i = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
        let n = lemma_place(l.acts, m.acts, i);
        assert(l.acts[n] == (Act::Tick { at: t }));
        let e = choose|e: int| 0 <= e < l.acts.len() && l.acts[e] == (Act::Tick { at: t });
        assert(e == n) by {
            if e < n {
                assert(l.acts[e] is Tick && l.acts[n] is Tick);
            } else if n < e {
                assert(l.acts[n] is Tick && l.acts[e] is Tick);
            }
        }
        lemma_starts_take(l.acts, n);
        lemma_starts_take(m.acts, i);
    }
}

/// One life: outside the corners the datagram ended it, by the acts with loss recovery's too.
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
        token_alone(h, at_read(h, ls[j], at), ev_data(h[at]), ev_peer(h[at])),
    ensures
        ending(h, cfg, m, in_turn(h, m, at)),
{
    let l = ls[j];
    lemma_blind_until(l, m, tick_of(h, at));
    lemma_blind_ends(h, l, m);
    reveal(reset_heard);
    let n = choose|n: int| #[trigger]
        there_by(h, l, at, n) && (was_over(h, cfg, l, n, at) || !token_alone(h, at_read(h, l, at), ev_data(h[at]), ev_peer(h[at])) || reset_then(l, n, at));
    assert(there_by(h, l, at, n));
    if !reset_then(l, n, at) {
        // it was over, and outside the corners `ending`
        assert(was_over(h, cfg, l, n, at) && ending(h, cfg, l, in_turn(h, l, at)));
        lemma_turn_alike(h, l, m, at);
        lemma_blind_ending(h, cfg, l, m, in_turn(h, l, at), in_turn(h, m, at));
        return;
    }
    let e = choose|e: int| n <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Reset { at });
    assert(crate::reset_out::reset_then(l, n, at));
    assert(strip(l.acts) == strip(m.acts)) by {
        reveal(same_life);
    }
    assert(0 <= e) by {
        assert(there_by(h, l, at, n));
    }
    let k = lemma_act_in(l.acts, m.acts, e);
    lemma_reset_ends(h, cfg, m, at, k);
}

/// The token is one for the life without loss recovery's acts if it is one for the life with them.
#[verifier::spinoff_prover]
proof fn lemma_token_blind(h: Seq<Ev>, l: Life, m: Life, at: int, d: Seq<u8>, to: Addr)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        until_tick(m, tick_of(h, at)) is Some,
        is_new_reset_to(h, at_read(h, m, at), d, to),
    ensures
        token_alone(h, at_read(h, l, at), d, to),
{
    let t = tick_of(h, at);
    crate::blind::lemma_until_value(h, l, m, t);
    let (u, w) = (at_read(h, l, at), at_read(h, m, at));
    let (x, y) = (until_tick(l, t)->0, until_tick(m, t)->0);
    assert(u.drop_last() =~= x && w.drop_last() =~= y);
    assert(strip(u) == strip(w));
    assert(starts(u) && starts(w));
    lemma_blind(h, u);
    lemma_blind(h, w);
    lemma_strip_len(u);
    lemma_strip_len(w);
    assert(first_scid(u) == first_scid(w)) by {
        assert(blank(u[0]) == blank(w[0]));
    }
    let i = choose|i: int| #[trigger] new_token_at(h, w, d, to, i);
    let f = frames_in(h, w)[i].f;
    let c = f->NewConnectionId_cid;
    let n = choose|n: int| 0 <= n < w.len() && #[trigger] sent_with(h, w[n], c, to);
    let k = lemma_place(u, w, n);
    assert(sent_with(h, u[k], c, to));
    assert(new_token_at(h, u, d, to, i));
    reveal(token_alone);
}

/// **`reset_seen` of every life but in the corners**: `ms` are the lives `ls` with loss recovery's acts among them.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        all_resets_heard(h, cfg, ls),
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]) && acts_reset(h, ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < ms.len(),
        !unlucky_turn(h, ms, at),
        until_tick(ms[j], tick_of(h, at)) is Some && !gone_by(ms[j], at),
        !reset_corner(h, cfg, ls, at, j),
    ensures
        reset_seen(h, cfg, ms[j], at_read(h, ms[j], at), in_turn(h, ms[j], at), at),
{
    assert(ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    if unlucky_turn(h, ls, at) {
        let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
        lemma_same_unlucky(h, ls, ms, r);
    }
    assert(reset_heard(h, cfg, ls[j], at)) by {
        reveal(all_resets_heard);
        assert(h[at] is Recv && ls[j] == ls[j]);
    }
    if is_new_reset_to(h, at_read(h, ms[j], at), ev_data(h[at]), ev_peer(h[at])) {
        lemma_token_blind(h, ls[j], ms[j], at, ev_data(h[at]), ev_peer(h[at]));
        lemma_one_heard(h, cfg, ls, ms[j], at, j);
    }
}

} // verus!

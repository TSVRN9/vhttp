//! What `master::hs_given_up` refuses: a server that others keep busy and that goes on with a handshake past its deadline.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;

verus! {

/// **A handshake served past its deadline under load** is refused: the connection was born, a clock read is past its deadline, more than
/// `slow_turns()` good turns later the clock is read again, and after that the connection, its handshake never complete, still does what only
/// an open one does. No wait need occur (`master::woken_by` judges those alone).
pub proof fn lemma_serves_past_deadline_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, p: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= p < i < ls[j].acts.len(),
        0 <= m <= n < clocks(h).len(),
        born(ls[j]) < clocks(h)[m],
        ev_now(h[clocks(h)[m]]) >= hs_deadline(time_of(h, ls[j].acts.take(1))),
        ls[j].acts[p] == (Act::Tick { at: clocks(h)[n] }),
        live_act(ls[j].acts[i]),
        unshaken(h, cfg, ls[j], i),
        lucky_turns(h, ls, m, n) > slow_turns(),
    ensures
        !hs_given_up(h, cfg, ls, j),
        !accounts(h, cfg, ls),
{
    reveal(hs_given_up);
    let (l, c) = (ls[j], clocks(h));
    assert(hs_given_up(h, cfg, ls, j) ==> (c[m] == c[m] && c[n] == c[n] && l.acts[p] == l.acts[p] && l.acts[i] == l.acts[i] ==> lucky_turns(h, ls, m, n)
        <= slow_turns()));
    if accounts(h, cfg, ls) {
        assert(hs_given_up(h, cfg, ls, j));
    }
}

/// **A wait set past the handshake's deadline** by a server that then goes on with the client is refused, at whatever addresses the client is.
pub proof fn lemma_waits_past_deadline_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, a: Seq<Act>)
    requires
        0 <= j < ls.len(),
        0 <= at < h.len(),
        h[at] matches Ev::Clock { slept: Some(Some(u)), .. } && u > hs_deadline(time_of(h, a.take(1))),
        until_tick(ls[j], at) == Some(a),
        works_on(ls[j].acts, a.len() as int),
        unshaken(h, cfg, ls[j], a.len() as int),
    ensures
        !woken_to_shake(h, cfg, ls[j]),
        !accounts(h, cfg, ls),
{
    reveal(woken_to_shake);
    assert(h[at] is Clock);
    if accounts(h, cfg, ls) {
        assert(woken_to_shake(h, cfg, ls[j]));
    }
}

/// What `woken_by` says of a client that stayed at one address it says of this too: the accepted histories meet it so.
pub proof fn lemma_woken_to_shake_too(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        woken_by(h, cfg, l),
    ensures
        woken_to_shake(h, cfg, l),
{
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at) matches Some(
        a,
    ) ==> works_on(l.acts, a.len() as int) && unshaken(h, cfg, l, a.len() as int) ==> (until matches Some(u) && u <= hs_deadline(
        time_of(h, a.take(1)),
    )) && time_of(h, a) < hs_deadline(time_of(h, a.take(1))))) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if until_tick(l, at) is Some {
                let a = until_tick(l, at)->0;
                if works_on(l.acts, a.len() as int) && unshaken(h, cfg, l, a.len() as int) {
                    reveal(woken_by);
                    assert(woke_by(h, cfg, l, at, until));
                    reveal(wakes_for);
                    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
                    assert(a == l.acts.take(i));
                    assert(a =~= l.acts.take(a.len() as int));
                    assert(!hs_complete(h, cfg, l, l.acts.take(a.len() as int)));
                }
            }
        }
    }
    reveal(woken_to_shake);
}

pub proof fn lemma_clocks_few(h: Seq<Ev>)
    ensures
        clocks(h).len() <= h.len(),
    decreases h.len(),
{
    if h.len() > 0 {
        lemma_clocks_few(h.drop_last());
    }
}

proof fn lemma_lucky_few(h: Seq<Ev>, ls: Seq<Life>, m: int, n: int)
    requires
        m <= n,
    ensures
        lucky_turns(h, ls, m, n) <= n - m,
    decreases n - m,
{
    if m < n {
        lemma_lucky_few(h, ls, m, n - 1);
    }
}

/// A history of no more than `slow_turns() + 1` clock reads is too short to break it: the accepted histories meet it so.
pub proof fn lemma_hs_given_up_short(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        clocks(h).len() <= slow_turns() + 1,
    ensures
        forall|j: int| #[trigger] hs_given_up(h, cfg, ls, j),
{
    assert forall|j: int| #[trigger] hs_given_up(h, cfg, ls, j) by {
        let c = clocks(h);
        assert forall|m: int, n: int| 0 <= m <= n < c.len() implies #[trigger] lucky_turns(h, ls, m, n) <= slow_turns() by {
            lemma_lucky_few(h, ls, m, n);
        }
        reveal(hs_given_up);
    }
}

} // verus!

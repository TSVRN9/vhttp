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

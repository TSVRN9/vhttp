//! `master::refused_live`, the part of "not `ending` before a `Refused` act" that is proved of the server: `act_ok` asks no less, and a
//! life that takes a packet in error behind the client's CONNECTION_CLOSE is refused.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;

verus! {

/// What the master asks of every act asks it.
pub proof fn lemma_life_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        refused_live(h, cfg, l),
{
    hide(act_ok);
    reveal(refused_live);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Refused implies live_before(h, cfg, l, l.acts.take(i)) by {
        reveal(live_before);
        let a = l.acts.take(i);
        assert(act_ok(h, cfg, l, a, l.acts[i]));
        lemma_not_ending(h, cfg, l, a, l.acts[i]);
    }
}

proof fn lemma_not_ending(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        x is Refused,
        act_ok(h, cfg, l, a, x),
    ensures
        closed_promptly(h, cfg, l, a),
        quiet_before(h, cfg, a),
{
    assert(!must_close(h, cfg, l, a));
    assert(a.take(a.len() as int) =~= a);
    assert(at_once(a, a.len() as int));
    reveal(unended);
    assert forall|n: int| !#[trigger] act_ends(h, cfg, a, n) by {
        if act_ends(h, cfg, a, n) {
            assert(must_end(h, cfg, l, a));
        }
    }
}

/// And it refuses a server that takes a packet in error once the client has closed.
pub proof fn lemma_refused_after_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len() && l.acts[i] is Refused,
        last_close(frames_in(h, l.acts.take(i))) is Some,
    ensures
        !refused_live(h, cfg, l),
{
    reveal(refused_live);
    reveal(live_before);
}

} // verus!

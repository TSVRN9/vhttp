//! `master::refused_live`, the part of "not `ending` before a `Refused` act" that is proved of the server: `life_ok` asks it beside
//! `act_ok`'s `still_up`, and a life that takes a packet in error behind the client's CONNECTION_CLOSE is refused.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;

verus! {

/// A life's account asks it.
pub proof fn lemma_life_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        refused_live(h, cfg, l),
{
    hide(act_ok);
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

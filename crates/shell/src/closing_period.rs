//! What `master::progress::ended_for` is where no packet is the last act: `kept_for`, or, after a close whose reason a packet brought, also the
//! periods that packet's cuts give (`ended_closed`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// Never more than `kept_for` at least: who waited as long as the acts in full ask has waited long enough. At most it is `kept_for`.
pub proof fn lemma_closed_bound(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    ensures
        !long ==> ended_closed(h, cfg, l, a, long) <= kept_for(h, cfg, l, a, long),
        long ==> ended_closed(h, cfg, l, a, long) == kept_for(h, cfg, l, a, long),
{
    reveal(ended_closed);
}

/// Where no packet brought the reason of a close of ours, it is `kept_for`.
pub proof fn lemma_closed_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    requires
        forall|s: int| !#[trigger] brought_close(h, cfg, l, a, s),
    ensures
        ended_closed(h, cfg, l, a, long) == kept_for(h, cfg, l, a, long),
{
    reveal(ended_closed);
}

/// What a brought reason asks of the close.
pub proof fn lemma_brought(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int)
    requires
        brought_close(h, cfg, l, a, s),
    ensures
        0 <= s < a.len() && a[s] is Opened,
        forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Opened),
        !must_close(h, cfg, l, a),
        closed_by_us(h, a) matches Some((app, c)) && !app && c != quic::codes::AEAD_LIMIT_REACHED && !may_close_read(h, cfg, l, a.take(s), false, c),
{
    reveal(brought_close);
}

/// After a brought reason the least time is no more than the period that packet's cuts give.
pub proof fn lemma_brought_least(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int)
    requires
        brought_close(h, cfg, l, a, s),
    ensures
        ended_closed(h, cfg, l, a, false) <= kept_upto(h, cfg, l, a.take(s + 1), a[s]->Opened_p.frames.len(), false),
{
    let t = choose|t: int| #[trigger] brought_close(h, cfg, l, a, t);
    lemma_one_bringer(h, cfg, l, a, s, t);
    reveal(ended_closed);
}

/// The one packet that brought it.
pub proof fn lemma_one_bringer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, t: int)
    requires
        brought_close(h, cfg, l, a, s),
        brought_close(h, cfg, l, a, t),
    ensures
        s == t,
{
    lemma_brought(h, cfg, l, a, s);
    lemma_brought(h, cfg, l, a, t);
    if s < t {
        assert(a[t] is Opened);
    } else if t < s {
        assert(a[s] is Opened);
    }
}

} // verus!

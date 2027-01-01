//! The other direction of `chal_wait::chal_told` (row mm-rec-paths): a challenge the acts sent to a path's address is in that
//! path's history (`asks::asks_told`), and, where no other act sent its data there, it was asked with the wait the statement
//! gives that act.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::asks::{asks_data, asks_told};
use crate::chal_wait::chal_told;
use crate::master::*;
use crate::theorem::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::{PathId, SpecOutPacket};
use quic::path::{expired, Paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{lemma_still_waits, path_ran};
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::asked_data;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;

verus! {

/// A challenge of a packet's frames is among the data its datagram asked.
pub(crate) proof fn lemma_asks_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, d: Seq<u8>, full: bool)
    requires
        0 <= j < ps.len(),
        ps[j].frames.contains(SpecFrame::PathChallenge(d)),
    ensures
        asks_in(frames_of(now, to, ps), full).contains((d, full)),
    decreases ps.len(),
{
    let q = ps.drop_last();
    let last = frs(ps.last().kind, ps.last().pn, now, to, ps.last().frames);
    assert(frames_of(now, to, ps) == frames_of(now, to, q) + last);
    if j < q.len() {
        assert(q[j] == ps[j]);
        lemma_asks_of(now, to, q, j, d, full);
        let i = choose|i: int| 0 <= i < asks_in(frames_of(now, to, q), full).len() && asks_in(frames_of(now, to, q), full)[i] == (d, full);
        let k = lemma_asks_left(frames_of(now, to, q), last, full);
        assert(asks_in(frames_of(now, to, ps), full)[i] == (d, full));
    } else {
        let i = choose|i: int| 0 <= i < ps[j].frames.len() && ps[j].frames[i] == SpecFrame::PathChallenge(d);
        assert(last[i].f == SpecFrame::PathChallenge(d));
        lemma_asks_has(frames_of(now, to, q) + last, frames_of(now, to, q).len() + i, d, full);
    }
}

/// The data of `x + y` begin with `x`'s.
proof fn lemma_asks_left(x: Seq<Fr>, y: Seq<Fr>, full: bool) -> (n: int)
    ensures
        asks_in(x, full).is_prefix_of(asks_in(x + y, full)),
        n == asks_in(x, full).len(),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_asks_left(x, y.drop_last(), full);
    }
    asks_in(x, full).len() as int
}

proof fn lemma_asks_has(fs: Seq<Fr>, i: int, d: Seq<u8>, full: bool)
    requires
        0 <= i < fs.len(),
        fs[i].f == SpecFrame::PathChallenge(d),
    ensures
        asks_in(fs, full).contains((d, full)),
    decreases fs.len(),
{
    let front = asks_in(fs.drop_last(), full);
    if i == fs.len() - 1 {
        assert(asks_in(fs, full) =~= front.push((d, full)));
        assert(asks_in(fs, full)[front.len() as int] == (d, full));
    } else {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_asks_has(fs.drop_last(), i, d, full);
        let k = choose|k: int| 0 <= k < front.len() && front[k] == (d, full);
        assert(asks_in(fs, full)[k] == (d, full));
    }
}

/// Since the challenge asked at `s` of `t` its history has its end: it was given up, replaced once its time was over, or answered.
pub open spec fn ended_after(t: Seq<AmpEv>, s: int) -> bool {
    exists|e: int| s < e < t.len() && ((#[trigger] t[e]) is Expired || t[e] is Started || (t[e] matches AmpEv::Answered(x) && x == t[s]->Asked_data))
}

} // verus!

//! A sent challenge that can still fail (RFC 9000 §8.2.4; row mm-rec-paths, the failing timer's road step), act by act: no
//! answer to it has counted since it went, its address was sent no later challenge, and no packet came from there once its
//! wait was over. Such a one whose wait is over has failed its address (`lemma_live_failed`).

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::counted::lemma_taken_push;
use crate::master::*;
use crate::theorem::{Addr, Ev, SpecConfig};
use quic::frame::SpecFrame;
use quic::datagram::SpecOutPacket;
use quic::codes::MIN_INITIAL_DATAGRAM;

verus! {

/// Act `n` sent `x` the challenge `d`, waited until `t`, and nothing since has met it: no answer counted for `x`, no act
/// after it asked `x` again, and no packet came from `x` at `t` or later.
pub open spec fn live_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr, d: Seq<u8>, t: int) -> bool {
    &&& asks_at(h, a, n, d, x) && t == waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)
    &&& !taken_for(h, a, n, x, d)
    &&& forall|i: int| n < i < a.len() ==> !#[trigger] asks_any(h, a, i, x) && !came_from(h, a, i, x, t)
}

/// Act `i` sent `x` a PATH_CHALLENGE, whatever its data.
pub open spec fn asks_any(h: Seq<Ev>, a: Seq<Act>, i: int, x: Addr) -> bool {
    exists|e: Seq<u8>| #[trigger] asks_at(h, a, i, e, x)
}

/// The send that is the last act is live, waited as long as the statement waits from the acts before it.
pub proof fn lemma_live_start(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, d: Seq<u8>)
    requires
        asks_at(h, a, a.len() - 1, d, x),
    ensures
        live_at(h, cfg, l, a, a.len() - 1, x, d, waits_until(h, cfg, l, a.drop_last(), ev_now(h[a.last()->Sent_at]), x)),
{
    hide(waits_until);
    let n = a.len() - 1;
    assert(a.take(n) =~= a.drop_last());
    reveal(taken_for);
}

/// An act put at the end that asks `x` nothing, takes no answer to `d` that counts and brings no packet from `x` at `t` or
/// later leaves the challenge live.
pub proof fn lemma_live_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, n: int, x: Addr, d: Seq<u8>, t: int)
    requires
        live_at(h, cfg, l, a, n, x, d, t),
        !asks_any(h, a.push(e), a.len() as int, x),
        !(answered_by(e, d) && answer_counts(h, since_drop(h, a, x), x, d, false)),
        !came_from(h, a.push(e), a.len() as int, x, t),
    ensures
        live_at(h, cfg, l, a.push(e), n, x, d, t),
{
    hide(waits_until);
    hide(answer_counts);
    let b = a.push(e);
    lemma_taken_push(h, a, e, n, x, d);
    assert(b[n] == a[n] && b.take(n) =~= a.take(n));
    assert forall|i: int| n < i < b.len() implies !#[trigger] asks_any(h, b, i, x) && !came_from(h, b, i, x, t) by {
        if i < a.len() {
            assert(b[i] == a[i] && b.take(i + 1) =~= a.take(i + 1));
            assert(!asks_any(h, a, i, x) && !came_from(h, a, i, x, t));
            assert forall|y: Seq<u8>| !#[trigger] asks_at(h, b, i, y, x) by {
                assert(!asks_at(h, a, i, y, x));
            }
        }
    }
}

/// A live challenge whose wait is over, to an address not validated, or one that carried no 1200 bytes and the challenge in
/// that many: the address has failed.
pub proof fn lemma_live_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr, d: Seq<u8>, t: int)
    requires
        live_at(h, cfg, l, a, n, x, d, t),
        t <= time_of(h, a),
        !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM,
    ensures
        path_failed(h, cfg, l, a, x),
{
    hide(waits_until);
    hide(path_failed);
    let ps = a[n]->Sent_ps;
    let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
    let k = lemma_frame_listed(0, x, ps, j, SpecFrame::PathChallenge(d));
    assert(frames_of(0, x, ps)[k].f == SpecFrame::PathChallenge(d));
    assert(ask_met(h, a, n, x, false));
    assert forall|i: int| n < i < a.len() implies !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t) by {
        assert(!asks_any(h, a, i, x));
        if ask_met(h, a, i, x, true) {
            let e = lemma_met_asks(h, a, i, x);
        }
    }
    assert(stands(h, cfg, l, a, n, x));
    lemma_met_failed(h, cfg, l, a, n, x);
}

/// What `master::path_failed` asks of the send `n` once its wait is over.
spec fn stands(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
    &&& t <= time_of(h, a)
    &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
    &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
}

/// `master::path_failed`, by the send that shows it.
proof fn lemma_met_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n < a.len(),
        ask_met(h, a, n, x, false),
        stands(h, cfg, l, a, n, x),
    ensures
        path_failed(h, cfg, l, a, x),
{
}

/// A frame of a packet of a datagram is one of its frames.
proof fn lemma_frame_listed(now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, f: SpecFrame) -> (k: int)
    requires
        0 <= j < ps.len(),
        ps[j].frames.contains(f),
    ensures
        0 <= k < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[k].f == f,
    decreases ps.len(),
{
    let q = ps.drop_last();
    let last = frs(ps.last().kind, ps.last().pn, now, to, ps.last().frames);
    assert(frames_of(now, to, ps) == frames_of(now, to, q) + last);
    if j < q.len() {
        assert(q[j] == ps[j]);
        lemma_frame_listed(now, to, q, j, f)
    } else {
        let i = choose|i: int| 0 <= i < ps[j].frames.len() && ps[j].frames[i] == f;
        assert(last[i].f == f);
        frames_of(now, to, q).len() + i
    }
}

/// An act whose challenge has been met asked one.
proof fn lemma_met_asks(h: Seq<Ev>, a: Seq<Act>, i: int, x: Addr) -> (d: Seq<u8>)
    requires
        0 <= i < a.len(),
        ask_met(h, a, i, x, true),
    ensures
        asks_at(h, a, i, d, x),
{
    let ps = a[i]->Sent_ps;
    let k = choose|k: int| 0 <= k < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[k]).f matches SpecFrame::PathChallenge(d)
        && taken_for(h, a, i, x, d) == true);
    let d = frames_of(0, x, ps)[k].f->PathChallenge_0;
    let j = lemma_listed_packet(0, x, ps, k);
    d
}

/// A frame of a datagram's list is of one of its packets.
proof fn lemma_listed_packet(now: u64, to: Addr, ps: Seq<SpecOutPacket>, k: int) -> (j: int)
    requires
        0 <= k < frames_of(now, to, ps).len(),
    ensures
        0 <= j < ps.len(),
        ps[j].frames.contains(frames_of(now, to, ps)[k].f),
    decreases ps.len(),
{
    let q = ps.drop_last();
    let last = frs(ps.last().kind, ps.last().pn, now, to, ps.last().frames);
    assert(frames_of(now, to, ps) == frames_of(now, to, q) + last);
    let front = frames_of(now, to, q).len();
    if k < front {
        let j = lemma_listed_packet(now, to, q, k);
        assert(q[j] == ps[j]);
        j
    } else {
        assert(last[k - front].f == ps.last().frames[k - front]);
        ps.len() - 1
    }
}

} // verus!

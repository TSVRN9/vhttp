//! A server path whose challenge's time has passed is one the acts hold failed (`master::path_failed`): the first half of the
//! road step of a timer that fails a path (row mm-rec-paths). `chal_wait::chal_told` gives the send and its wait; `unmet` is
//! what the acts must still say of that challenge.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_wait::chal_told;
use crate::master::*;
use crate::theorem::{Addr, Ev, SpecConfig};
use quic::api_spec::path_heard::tr;
use quic::api_spec::path_run::{asked_at, lemma_asked, path_ran};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::path::{expired, Paths};

verus! {

/// The acts have no answer to the data `d` that counts, and nothing since a send of it to `x` that keeps `x` from failing: no
/// later challenge to `x` answered, no packet of the client's from `x` once the wait was over, and `x` not validated with
/// 1200 bytes.
pub open spec fn unmet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, d: Seq<u8>) -> bool {
    &&& !taken_for(h, a, x, d)
    &&& forall|n: int| #[trigger] asks_at(h, a, n, d, x) ==> {
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
        &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
    }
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

/// A send of the data `d`, unanswered, is a challenge out.
proof fn lemma_send_met(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, d: Seq<u8>)
    requires
        asks_at(h, a, n, d, x),
        !taken_for(h, a, x, d),
    ensures
        ask_met(h, a, n, x, false),
{
    let ps = a[n]->Sent_ps;
    let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
    let k = lemma_frame_listed(0, x, ps, j, SpecFrame::PathChallenge(d));
    assert(frames_of(0, x, ps)[k].f == SpecFrame::PathChallenge(d));
}

/// The history of a path whose timed challenge has run out has the send it was timed from, three PTOs or more ago.
proof fn lemma_expired_asked(ps: Paths, q: PathId, now: u64) -> (s: int)
    requires
        ps.wf(),
        ps.has(q),
        expired(ps.path(q), now),
        now < u64::MAX,
    ensures
        ps.ever(q),
        0 <= s < tr(ps, q).len(),
        tr(ps, q)[s] is Asked,
        tr(ps, q)[s]->Asked_data@ == (ps.path(q).challenge->0).0@,
        tr(ps, q)[s]->Asked_now + 3 * tr(ps, q)[s]->Asked_pto_us <= now,
{
    ps.lemma_wf();
    ps.lemma_val(q);
    let y = ps.path(q);
    assert(ps.has(q) && ps.ever(q));
    assert(quic::path::path_ok(y));
    reveal(path_ran);
    let s = lemma_asked(y.amp_trace);
    assert(tr(ps, q) == y.amp_trace);
    s
}

/// A challenge of `a` out past its wait, `unmet`: its address has failed.
proof fn lemma_out_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, d: Seq<u8>, n: int)
    requires
        unmet(h, cfg, l, a, x, d),
        asks_at(h, a, n, d, x),
        waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a),
    ensures
        path_failed(h, cfg, l, a, x),
{
    lemma_send_met(h, a, n, x, d);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// The server's challenge on path `q` has run out at `now`, no later than the acts' time: `q`'s address has failed by the acts.
pub proof fn lemma_expired_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Paths, m: Map<PathId, Addr>, q: PathId, now: u64)
    requires
        chal_told(h, cfg, l, a, ps, m),
        ps.wf(),
        ps.has(q),
        expired(ps.path(q), now),
        now < u64::MAX,
        now <= time_of(h, a),
        unmet(h, cfg, l, a, m[q], (ps.path(q).challenge->0).0@),
    ensures
        path_failed(h, cfg, l, a, m[q]),
{
    hide(waits_until);
    hide(path_failed);
    let s = lemma_expired_asked(ps, q, now);
    let d = (ps.path(q).challenge->0).0@;
    let x = m[q];
    assert(m.contains_key(q) && exists|n: int| #[trigger] asks_at(h, a, n, d, x) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)
        == tr(ps, q)[s]->Asked_now + 3 * tr(ps, q)[s]->Asked_pto_us);
    let n = choose|n: int| #[trigger] asks_at(h, a, n, d, x) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)
        == tr(ps, q)[s]->Asked_now + 3 * tr(ps, q)[s]->Asked_pto_us;
    lemma_out_failed(h, cfg, l, a, x, d, n);
}

} // verus!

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

/// The data of an act that asks `x` are among all that the acts asked `x`.
proof fn lemma_data_has(h: Seq<Ev>, a: Seq<Act>, n: int, d: Seq<u8>, x: Addr)
    requires
        asks_at(h, a, n, d, x),
    ensures
        asks_data(h, a, x).contains(d),
    decreases a.len(),
{
    let front = asks_sent_to(h, a.drop_last(), x);
    let all = asks_sent_to(h, a, x);
    let k = if n == a.len() - 1 {
        let (at, ps) = (a[n]->Sent_at, a[n]->Sent_ps);
        let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
        let full = ev_data(h[at]).len() >= 1200;
        let own = asks_in(frames_of(ev_now(h[at]), x, ps), full);
        lemma_asks_of(ev_now(h[at]), x, ps, j, d, full);
        let i = choose|i: int| 0 <= i < own.len() && own[i] == (d, full);
        assert(a.last() == a[n]);
        assert(all == front + own);
        assert(all[front.len() + i] == (d, full));
        front.len() + i
    } else {
        assert(a.drop_last()[n] == a[n]);
        lemma_data_has(h, a.drop_last(), n, d, x);
        let i = choose|i: int| 0 <= i < asks_data(h, a.drop_last(), x).len() && asks_data(h, a.drop_last(), x)[i] == d;
        assert(all[i] == front[i]);
        i
    };
    assert(asks_data(h, a, x)[k] == d);
}

/// A history whose challenges' data have `d` asked it.
proof fn lemma_data_asked(t: Seq<AmpEv>, d: Seq<u8>) -> (s: int)
    requires
        asked_data(t).contains(d),
    ensures
        0 <= s < t.len(),
        t[s] is Asked,
        t[s]->Asked_data@ == d,
    decreases t.len(),
{
    assert(t.len() > 0);
    if t.last() matches AmpEv::Asked { data, .. } && data@ == d {
        t.len() - 1
    } else {
        let i = choose|i: int| 0 <= i < asked_data(t).len() && asked_data(t)[i] == d;
        let front = asked_data(t.drop_last());
        assert(i < front.len()) by {
            if i >= front.len() {
                assert(t.last() is Asked);
                assert(asked_data(t)[i] == t.last()->Asked_data@);
            }
        }
        assert(front[i] == d);
        lemma_data_asked(t.drop_last(), d)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// Act `n` sent the data `d` to the address of path `p`, and no other act did: `p`'s history asked `d`, three of the PTOs of then
/// before the wait the statement gives the act was over.
pub proof fn lemma_act_asked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>, p: PathId, n: int, d: Seq<u8>) -> (s: int)
    requires
        chal_told(h, cfg, l, a, c.paths.paths, m),
        asks_told(h, a, c, m),
        c.paths.paths.ever(p),
        m.contains_key(p),
        asks_at(h, a, n, d, m[p]),
        forall|n2: int| #[trigger] asks_at(h, a, n2, d, m[p]) ==> n2 == n,
    ensures
        ({
            let t = tr(c.paths.paths, p);
            &&& 0 <= s < t.len()
            &&& t[s] is Asked
            &&& t[s]->Asked_data@ == d
            &&& t[s]->Asked_now + 3 * t[s]->Asked_pto_us == waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), m[p])
        }),
{
    lemma_data_has(h, a, n, d, m[p]);
    assert(asks_data(h, a, m[p]) == asked_data(tr(c.paths.paths, p))) by {
        reveal(asks_told);
    }
    let s = lemma_data_asked(tr(c.paths.paths, p), d);
    let n2 = choose|n2: int| #[trigger] asks_at(h, a, n2, tr(c.paths.paths, p)[s]->Asked_data@, m[p]) && waits_until(h, cfg, l, a.take(n2),
        ev_now(h[a[n2]->Sent_at]), m[p]) == tr(c.paths.paths, p)[s]->Asked_now + 3 * tr(c.paths.paths, p)[s]->Asked_pto_us;
    assert(n2 == n);
    s
}

/// Since the challenge asked at `s` of `t` its history has its end: it was given up, replaced once its time was over, or answered.
pub open spec fn ended_after(t: Seq<AmpEv>, s: int) -> bool {
    exists|e: int| s < e < t.len() && ((#[trigger] t[e]) is Expired || t[e] is Started || (t[e] matches AmpEv::Answered(x) && x == t[s]->Asked_data))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// ... and where the connection has served its due timers (`wake::timers_run`: path `p`'s deadline has not passed at `now`)
/// while the statement's wait for act `n` has: the history ended that challenge, or it went short of 1200 bytes and an earlier
/// answer validated the path (§8.2.1).
pub proof fn lemma_wait_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>, p: PathId, n: int, d: Seq<u8>,
    now: u64) -> (s: int)
    requires
        chal_told(h, cfg, l, a, c.paths.paths, m),
        asks_told(h, a, c, m),
        c.paths.paths.wf(),
        c.paths.paths.has(p),
        m.contains_key(p),
        asks_at(h, a, n, d, m[p]),
        forall|n2: int| #[trigger] asks_at(h, a, n2, d, m[p]) ==> n2 == n,
        now < u64::MAX,
        !expired(c.paths.paths.path(p), now),
        waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), m[p]) <= now,
    ensures
        ({
            let t = tr(c.paths.paths, p);
            &&& 0 <= s < t.len()
            &&& t[s] is Asked && t[s]->Asked_data@ == d
            &&& ended_after(t, s) || !t[s]->Asked_padded && c.paths.paths.path(p).state is Validated
        }),
{
    let ps = c.paths.paths;
    ps.lemma_wf();
    ps.lemma_val(p);
    let y = ps.path(p);
    assert(ps.ever(p));
    let s = lemma_act_asked(h, cfg, l, a, c, m, p, n, d);
    let t = tr(ps, p);
    assert(quic::path::path_ok(y));
    assert(t == y.amp_trace);
    if !ended_after(t, s) {
        reveal(path_ran);
        assert forall|e: int| s < e < t.len() implies (#[trigger] t[e] matches AmpEv::Expired { now, .. } ==> now < spec_sat_add(t[s]->Asked_now, spec_sat3(t[s]->Asked_pto_us))) by {}
        assert forall|e: int| s < e < t.len() implies (#[trigger] t[e] matches AmpEv::Started { now, .. } ==> now < spec_sat_add(t[s]->Asked_now, spec_sat3(t[s]->Asked_pto_us))) by {}
        assert forall|e: int| s < e < t.len() implies (#[trigger] t[e] matches AmpEv::Answered(x) ==> x != t[s]->Asked_data) by {}
        lemma_still_waits(t, s);
    }
    s
}

} // verus!

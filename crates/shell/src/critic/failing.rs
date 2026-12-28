//! When a path validation has to end, and whom its end excuses (`master::fails_at`, `master::given_up`; docs/rca/2026-12-28-validation-slept-through.md).
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// The client moved to `x`, or seems to, and is silent. The server sent `x` a challenge (act `n`), which has no answer, and sleeps past the latest time at which
/// that validation is over: it does not go back to the address it had validated.
pub proof fn lemma_failing_overslept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int, x: Addr)
    requires
        !ending(h, cfg, l, a),
        current_path(h, cfg, l, a) == x && !validated(h, a, x),
        0 <= n < a.len() && challenged(h, a, n, x, false),
        forall|m: int, b: bool| n < m < a.len() ==> !#[trigger] challenged(h, a, m, x, b),
        forall|m: int| n < m < a.len() ==> #[trigger] current_path(h, cfg, l, a.take(m)) == x,
        until matches Some(u) ==> u > fails_by(h, cfg, l, a, n, x),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let t = fails_by(h, cfg, l, a, n, x);
    assert(fails_at(h, cfg, l, a, t));
    crate::critic::master_rejects::lemma_oversleeps_rejects(h, cfg, l, a, until, t);
}

/// It is one time, and not before the challenge has waited as long as `waits_until` has it wait: a server that wakes then is not refused for this.
pub proof fn lemma_fails_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr, t: int)
    requires
        fails_at(h, cfg, l, a, t),
        current_path(h, cfg, l, a) == x,
        0 <= n < a.len() && challenged(h, a, n, x, false),
        forall|m: int, b: bool| n < m < a.len() ==> !#[trigger] challenged(h, a, m, x, b),
    ensures
        t == fails_by(h, cfg, l, a, n, x),
        t >= waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x),
{
    let k = choose|k: int| 0 <= k < a.len() && #[trigger] challenged(h, a, k, x, false) && t == fails_by(h, cfg, l, a, k, x) && forall|m: int, b: bool|
        k < m < a.len() ==> !#[trigger] challenged(h, a, m, x, b);
    assert(k == n);
}

/// On a path that is validated and carries 1200 bytes nothing is due, whatever challenge is out.
pub proof fn lemma_sound_path_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, t: int)
    requires
        current_path(h, cfg, l, a) == x,
        validated(h, a, x) && carried_full(h, a, x),
    ensures
        !fails_at(h, cfg, l, a, t),
{
}

/// `given_up` as it was: only what came from `x` once the challenge's time was over spoke against it.
pub open spec fn given_up_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| #[trigger] crate::critic::cut_short::out_of_time(h, cfg, l, a, n, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10
//# An endpoint MAY discard connection state if it does not have a
//# validated path on which it can send packets; see Section 8.2.
/// The client left the validated address `x`, so the server challenged it there (act `n`, §9.3.3); it came back before that challenge's time was over (act `i`), asked for
/// something, and waits. A server that sleeps on the request was excused, as was one that dropped the connection: the client had said nothing
/// since that time.
pub proof fn lemma_client_there_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int, i: int, x: Addr, c: Seq<u8>, id: u64)
    requires
        validated(h, a, x) && carried_full(h, a, x) && cid_for(h, a, c, x),
        crate::critic::cut_short::out_of_time(h, cfg, l, a, n, x),
        i < a.len() && is_at(h, a, i, x),
        forall|m: int| 0 <= m < a.len() && #[trigger] challenged(h, a, m, x, false) ==> m < i,
        // the request
        !ending(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        owed_reply(h, cfg, a, id) is Some,
        !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !answered(h, cfg, l, a, id) && !clogged(h, l, a),
        !over_their_limit(h, cfg, l, a, id) && !turned_away(h, l, a, id) && !turns_away(h, l, a, id) && !stream_error(h, a, id),
    ensures
        given_up_before(h, cfg, l, a, x),
        !given_up(h, cfg, l, a, x),
        !no_path(h, cfg, l, a),
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_there(h, cfg, l, a, i, x);
    assert(cid_for(h, a, c, x));
    crate::critic::master_rejects::lemma_sleeps_on_request_rejects(h, cfg, l, a, until, id);
}

proof fn lemma_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, x: Addr)
    requires
        validated(h, a, x) && carried_full(h, a, x),
        i < a.len() && is_at(h, a, i, x),
        forall|m: int| 0 <= m < a.len() && #[trigger] challenged(h, a, m, x, false) ==> m < i,
    ensures
        !given_up(h, cfg, l, a, x),
{
    crate::critic::cut_short::lemma_failed_is_given_up(h, cfg, l, a, x);
    if given_up(h, cfg, l, a, x) {
        let n = choose|n: int| #[trigger] challenged(h, a, n, x, false) && 0 <= n < a.len() && forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !is_at(h, a, i, x);
        assert(n < i);
        let _ = challenged(h, a, i, x, true);
        assert(false);
    }
}

/// The near case: the client left `x` and was not there since, though a packet that it sent from there before may have come late (`p.pn` is not the newest). The path is given up
/// as before.
pub proof fn lemma_left_is_given_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        crate::critic::cut_short::out_of_time(h, cfg, l, a, n, x),
        forall|i: int| n < i < a.len() ==> !#[trigger] is_at(h, a, i, x),
    ensures
        given_up(h, cfg, l, a, x),
{
    assert(challenged(h, a, n, x, false));
}

/// What is given up now was given up before: the clause lets nothing new pass.
pub proof fn lemma_no_wider(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    ensures
        given_up(h, cfg, l, a, x) ==> given_up_before(h, cfg, l, a, x),
{
    if given_up(h, cfg, l, a, x) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) && {
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)
        };
        assert(crate::critic::cut_short::out_of_time(h, cfg, l, a, n, x));
    }
}

/// The lawful cases above, for `critic::lemma_open_findings`.
pub proof fn lemma_failing_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, t: int, x: Addr) {
    lemma_no_wider(h, cfg, l, a, x);
    if crate::critic::cut_short::out_of_time(h, cfg, l, a, n, x) && forall|i: int| n < i < a.len() ==> !#[trigger] is_at(h, a, i, x) {
        lemma_left_is_given_up(h, cfg, l, a, n, x);
    }
    if current_path(h, cfg, l, a) == x {
        if validated(h, a, x) && carried_full(h, a, x) {
            lemma_sound_path_waits(h, cfg, l, a, x, t);
        } else if fails_at(h, cfg, l, a, t) && 0 <= n < a.len() && challenged(h, a, n, x, false) && forall|m: int, b: bool|
            n < m < a.len() ==> !#[trigger] challenged(h, a, m, x, b) {
            lemma_fails_once(h, cfg, l, a, n, x, t);
        }
    }
}

} // verus!

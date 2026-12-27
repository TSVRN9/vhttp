//! What `master::woken_by` refuses: a wait set to end after the connection has been idle too long, or after the handshake's deadline,
//! of a connection that was open when it began: it outlived the wait, or nothing had ended it. The good run (critic/get) sleeps once with its connection open, and is let.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::lemma_event;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// The clock read `h[at]` is act `i` of the life, once, and its wait was to end at `until`.
pub open spec fn read_at(h: Seq<Ev>, l: Life, at: int, i: int, until: Option<u64>) -> bool {
    &&& 0 <= at < h.len() && 0 <= i < l.acts.len()
    &&& h[at] matches Ev::Clock { slept, .. } && slept == Some(until)
    &&& l.acts[i] == (Act::Tick { at })
    &&& forall|n: int| 0 <= n < l.acts.len() && #[trigger] l.acts[n] == (Act::Tick { at }) ==> n == i
}

proof fn lemma_read_at(h: Seq<Ev>, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
    ensures
        until_tick(l, at) == Some(l.acts.take(i)),
{
    assert(exists|n: int| 0 <= n < l.acts.len() && l.acts[n] == (Act::Tick { at }));
}

/// A wait of an open connection that its idle timeout could not have ended: refused.
pub proof fn lemma_overslept_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        waits_open(h, l, l.acts.take(i), at),
        idle_end(h, cfg, l, l.acts.take(i)) matches Some(t) && !(until matches Some(u) && u <= t),
    ensures
        !woken_by(h, cfg, l),
{
    reveal(woken_by);
    reveal(wakes_for);
    lemma_read_at(h, l, at, i, until);
    if woken_by(h, cfg, l) {
        assert(h[at] is Clock);
        assert(woke_by(h, cfg, l, at, until));
    }
}

/// ... or one that its handshake's deadline could not.
pub proof fn lemma_slow_handshake_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        waits_open(h, l, l.acts.take(i), at),
        !hs_complete(h, cfg, l, l.acts.take(i)),
        !(until matches Some(u) && u <= hs_deadline(time_of(h, l.acts.take(i).take(1)))),
    ensures
        !woken_by(h, cfg, l),
{
    reveal(woken_by);
    reveal(wakes_for);
    lemma_read_at(h, l, at, i, until);
    if woken_by(h, cfg, l) {
        assert(h[at] is Clock);
        assert(woke_by(h, cfg, l, at, until));
    }
}

/// A server that went on with a client past the handshake's deadline, or past the idle timeout, and then waited with nothing else to do: refused,
/// however soon that wait was to end.
pub proof fn lemma_kept_past_deadline_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        !hs_complete(h, cfg, l, l.acts.take(i)) && hs_deadline(time_of(h, l.acts.take(i).take(1))) <= time_of(h, l.acts.take(i)) || (idle_end(
            h, cfg, l, l.acts.take(i)) matches Some(t) && t <= time_of(h, l.acts.take(i))),
    ensures
        !woken_by(h, cfg, l),
{
    reveal(woken_by);
    reveal(wakes_for);
    lemma_read_at(h, l, at, i, until);
    if woken_by(h, cfg, l) {
        assert(h[at] is Clock);
        assert(woke_by(h, cfg, l, at, until));
    }
}

/// So the master statement refuses the history, if the client stayed at one address.
pub proof fn lemma_woken_late_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, x: Addr)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        !woken_by(h, cfg, ls[j]),
    ensures
        !recovery_proved(h, cfg, ls),
{
}

/// The server slept on past the end of a connection that fell silent, and dropped it when it woke: its last wait, refused too.
pub proof fn lemma_last_wait_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, x: Addr, at: int, i: int)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        read_at(h, ls[j], at, i, None),
        !works_on(ls[j].acts, i),
        !gone_else(h, ls[j].acts.take(i), at),
        idle_end(h, cfg, ls[j], ls[j].acts.take(i)) is Some,
    ensures
        !recovery_proved(h, cfg, ls),
{
    lemma_overslept_rejects(h, cfg, ls[j], at, i, None);
}

/// A life whose connection does no more after a clock read, and had ended before it, has no wait to answer for.
pub proof fn lemma_no_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] is Tick ==> !works_on(l.acts, i) && forall|at: int| #[trigger] gone_else(h, l.acts.take(i), at),
    ensures
        woken_by(h, cfg, l),
{
    reveal(woken_by);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> woke_by(h, cfg, l, at, until)) by {
        if until_tick(l, at) is Some {
            let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
            assert(until_tick(l, at) == Some(l.acts.take(i)));
            assert(l.acts[i] is Tick);
        }
    }
}

/// The good run sleeps with its connection open, by its idle timeout, and works on when its client closed.
pub proof fn lemma_good_woken(r: Run)
    requires
        good_run(r),
    ensures
        woken_by(hist(r), r.cfg, life(r)),
        !r.idle && !lossy(r) ==> read_at(hist(r), life(r), 13 + z(r), 15, Some(nap(r))) && works_on(life(r).acts, 15),
{
    if !r.idle && !lossy(r) {
        lemma_good_works_on(r);
    }
    let (h, l) = (hist(r), life(r));
    let a = upto(r, 15);
    reveal(woken_by);
    lemma_event(r);
    crate::critic::get::whole::lemma_kinds(r);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> woke_by(h, r.cfg, l, at, until)) by {
        if h[at] is Clock && h[at]->slept is Some && until_tick(l, at) is Some {
            let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
            assert(l.acts[i] == act(r, i));
            assert(at == 13 + z(r) && i == 15);
            assert(l.acts.take(15) =~= a);
            lemma_good_wakes(r);
        }
    }
}

/// It waits before its idle timeout is over, and to no later.
#[verifier::spinoff_prover]
proof fn lemma_good_wakes(r: Run)
    requires
        good_run(r),
    ensures
        wakes_for(hist(r), r.cfg, life(r), upto(r, 15), Some(nap(r))),
{
    crate::critic::get::asleep::lemma_active(r);
    crate::critic::get::state::lemma_complete(r, 15);
    crate::critic::get::folds::lemma_when(r, 15);
    reveal(wakes_for);
}

/// ... and does work on: what the clause asks is asked of a run there is.
proof fn lemma_good_works_on(r: Run)
    requires
        good_run(r),
        !r.idle && !lossy(r),
    ensures
        read_at(hist(r), life(r), 13 + z(r), 15, Some(nap(r))),
        works_on(life(r).acts, 15),
{
    let l = life(r);
    lemma_event(r);
    assert(l.acts[16] == act(r, 16));
    assert(live_act(l.acts[16]));
    assert(hist(r)[13 + z(r)] is Clock);
    assert(l.acts[15] == act(r, 15));
    assert forall|n: int| 0 <= n < l.acts.len() && #[trigger] l.acts[n] == (Act::Tick { at: 13 + z(r) }) implies n == 15 by {
        assert(l.acts[n] == act(r, n));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The total length of time over which consecutive PTOs expire is
//# limited by the idle timeout.
/// OPEN (row audit-silent-client): it is not, in the statement. The client was last heard of at `last_active`, `n` probe timeouts of `b`, doubled each time,
/// expired since, each on time, and the server now waits for the next: the wait is let, and the state of the connection may not go before it
/// (`waited_at`), whatever `n` is. Thirty of them take over twelve days, with a PTO of a millisecond and a `max_idle_timeout` of a second too.
#[verifier::spinoff_prover]
pub proof fn lemma_silence_without_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: int, u: u64)
    requires
        hs_complete(h, cfg, l, a),
        three_ptos(h, cfg, l, a) == 3 * b,
        b >= 1000,
        time_of(h, a) == last_active(h, a) + b * (pow2(pto_count(h, cfg, l, a)) - 1),
        u == time_of(h, a) + b * pow2(pto_count(h, cfg, l, a)),
        time_of(h, a) < u64::MAX,
    ensures
        wakes_for(h, cfg, l, a, Some(u)),
        !waited_at(h, cfg, l, a, a.len() as int),
        pto_count(h, cfg, l, a) >= 30 ==> time_of(h, a) - last_active(h, a) > 12 * 24 * 3600 * 1_000_000,
{
    reveal(wakes_for);
    let n = pto_count(h, cfg, l, a);
    let q = pow2(n) as int;
    vstd::arithmetic::power2::lemma_pow2_pos(n);
    assert((3 * b) * q == 3 * (b * q)) by (nonlinear_arith);
    assert(b * (q - 1) == b * q - b) by (nonlinear_arith);
    assert(b * q > 0) by (nonlinear_arith)
        requires
            b >= 1000,
            q >= 1,
    ;
    assert(a.take(a.len() as int) =~= a);
    if n >= 30 {
        if n > 30 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(30, n);
        }
        vstd::arithmetic::power2::lemma2_to64();
        assert(b * q >= 1000 * 0x4000_0000) by (nonlinear_arith)
            requires
                b >= 1000,
                q >= 0x4000_0000,
        ;
        assert(b * (q - 1) >= 1000 * (0x4000_0000 - 1)) by (nonlinear_arith)
            requires
                b >= 1000,
                q >= 0x4000_0000,
        ;
    }
}

/// `critic::lemma_open_findings` for a client that is silent (row audit-silent-client).
pub proof fn lemma_silent_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64) {
    let b = three_ptos(h, cfg, l, a) / 3;
    let q = pow2(pto_count(h, cfg, l, a));
    if hs_complete(h, cfg, l, a) && three_ptos(h, cfg, l, a) == 3 * b && b >= 1000 && time_of(h, a) == last_active(h, a) + b * (q - 1) && u
        == time_of(h, a) + b * q && time_of(h, a) < u64::MAX {
        lemma_silence_without_end(h, cfg, l, a, b, u);
    }
}

} // verus!

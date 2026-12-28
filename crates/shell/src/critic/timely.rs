//! `reason_ok`'s last clause (RFC 9000 §11): a violation is not passed over for a milder code. The lawful close that it refused (MM-155,
//! docs/rca/2026-12-25-violation-behind-the-close.md), the breach that it still refuses, and `closes_timely`, the clause proved of the server.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // a lemma: erased in a plain build
use crate::critic::closes::lemma_frame_known;
use crate::master::*;
use crate::theorem::*;
use quic::codes::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# In particular, an endpoint MAY use any applicable error
//# code when it detects an error condition; a generic error code (such
//# as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
//# of specific error codes.
/// MM-155 (fixed), which was too strict: one packet brings CRYPTO data past what the server buffers, for which it may close, and behind it a
/// frame that breaks a rule. The server closes for the first and reads no further; the clause asked for the code of the second.
pub proof fn lemma_unread_violation_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, c: u64)
    requires
        0 <= n < a.len() && !must_close(h, cfg, l, a.take(n)) && at_once(a, n),
        must_close(h, cfg, l, a) && !closed_by_them(h, a) && !broken(h, cfg, l, a, false, c),
        may_close(h, cfg, l, a, false, c) && closed_by_us(h, a) is None,
    ensures
        reason_ok(h, cfg, l, a, false, c),
{
    lemma_timely_at(h, cfg, l, a, n);
    lemma_milder_fine(h, cfg, l, a, c);
}

proof fn lemma_timely_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 <= n < a.len() && !must_close(h, cfg, l, a.take(n)) && at_once(a, n),
    ensures
        closed_promptly(h, cfg, l, a),
{
    hide(must_close);
}

#[verifier::spinoff_prover]
proof fn lemma_milder_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64)
    requires
        closed_promptly(h, cfg, l, a),
        may_close(h, cfg, l, a, false, c) && closed_by_us(h, a) is None,
    ensures
        reason_ok(h, cfg, l, a, false, c),
{
}

/// What a packet refused must end, it must end after it.
proof fn lemma_refused_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, n: int)
    requires
        0 <= i < n <= a.len(),
        a[i] is Refused,
    ensures
        must_close(h, cfg, l, a.take(n)),
{
    assert(a.take(n)[i] is Refused);
    assert(must_end(h, cfg, l, a.take(n)));
}

/// A packet was refused, and the clock was read before the next one came: too late for a milder code.
#[verifier::spinoff_prover]
proof fn lemma_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, t: int, m: int)
    requires
        0 <= i < t < m < a.len(),
        a[i] is Refused && a[t] is Tick && takes_in(a[m]),
    ensures
        !closed_promptly(h, cfg, l, a),
        must_close(h, cfg, l, a),
{
    assert forall|n: int| 0 <= n <= a.len() && !must_close(h, cfg, l, #[trigger] a.take(n)) implies !at_once(a, n) by {
        if i < n {
            lemma_refused_ends(h, cfg, l, a, i, n);
        }
        assert(n <= t && a[t] is Tick && takes_in(a[m]));
    }
    lemma_refused_ends(h, cfg, l, a, i, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
}

/// The breach: act `i` refused a packet, the server read its clock, took in another, and closed for a reason `c` that is no violation. Such a
/// server went on with a connection that it had to end.
pub proof fn lemma_violation_passed_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, i: int, t: int, m: int, j: int, x: int, c: u64)
    requires
        0 <= k < ls.len() && 0 <= i < t < m < n < ls[k].acts.len(),
        ls[k].acts[i] is Refused && ls[k].acts[t] is Tick && ls[k].acts[m] is Opened,
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() && ps[j].kind is OneRtt && (ps[j].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == c),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), false, c),
        !closed_by_them(h, ls[k].acts.take(n)) && closed_by_us(h, ls[k].acts.take(n)) is None,
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_life_passes(h, cfg, ls[k], n, i, t, m, j, x, c);
}

#[verifier::spinoff_prover]
proof fn lemma_life_passes(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, i: int, t: int, m: int, j: int, x: int, c: u64)
    requires
        0 <= i < t < m < n < l.acts.len(),
        l.acts[i] is Refused && l.acts[t] is Tick && l.acts[m] is Opened,
        l.acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() && ps[j].kind is OneRtt && (ps[j].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == c),
        !broken(h, cfg, l, l.acts.take(n), false, c),
        !closed_by_them(h, l.acts.take(n)) && closed_by_us(h, l.acts.take(n)) is None,
    ensures
        !closes_timely(h, cfg, l),
{
    hide(not_milder);
    let a = l.acts.take(n);
    assert(a[i] == l.acts[i] && a[t] == l.acts[t] && a[m] == l.acts[m]);
    lemma_late_milder(h, cfg, l, a, i, t, m, c);
    if closes_timely(h, cfg, l) {
        lemma_close_at(h, cfg, l, n, j, x, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_late_milder(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, t: int, m: int, c: u64)
    requires
        0 <= i < t < m < a.len(),
        a[i] is Refused && a[t] is Tick && takes_in(a[m]),
        !broken(h, cfg, l, a, false, c) && !closed_by_them(h, a) && closed_by_us(h, a) is None,
    ensures
        !not_milder(h, cfg, l, a, false, c),
{
    lemma_late(h, cfg, l, a, i, t, m);
}

/// What `closes_timely` says of one close in 1-RTT.
#[verifier::spinoff_prover]
proof fn lemma_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, x: int, c: u64)
    requires
        closes_timely(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() && ps[j].kind is OneRtt && (ps[j].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == c),
    ensures
        not_milder(h, cfg, l, l.acts.take(n), false, c),
{
    hide(not_milder);
    let ps = l.acts[n]->Sent_ps;
    assert(dgram_timely(h, cfg, l, l.acts.take(n), ps));
    let f = ps[j].frames[x];
    assert(f is ConnectionClose);
}

// ---- `closes_timely` is `close_ok`'s ----

#[verifier::spinoff_prover]
proof fn lemma_ok_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        close_ok(h, cfg, l, a, k, app, c),
    ensures
        close_timely(h, cfg, l, a, k, app, c),
{
    hide(not_milder);
    if !app && !reason_ok(h, cfg, l, a, false, c) {
        let y = choose|y: u64| #[trigger] reason_ok(h, cfg, l, a, true, y);
        assert(app_known(h, cfg, l, a, y));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_one_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        ps[j].frames[i] matches SpecFrame::ConnectionClose { app, error_code, .. } ==> close_timely(h, cfg, l, a, ps[j].kind, app, error_code),
{
    hide(close_timely);
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    let f = ps[j].frames[i];
    assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f));
    if f is ConnectionClose {
        lemma_frame_known(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f);
        lemma_ok_timely(h, cfg, l, a, ps[j].kind, f->app, f->ConnectionClose_error_code);
    }
}

/// At each moment before act `n` and after a clock read that followed the request to stop, something had to end the connection.
#[verifier::opaque]
pub open spec fn bound_since_asked(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    forall|t: int, k: int| 0 <= t < k <= n && (#[trigger] l.acts[t] matches Act::Tick { at } && stopped(h, at)) ==> #[trigger] must_close(h, cfg, l,
        l.acts.take(k))
}

/// A server that had to end a connection at each moment since it was asked to stop sends no H3_NO_ERROR: it found the violation before it was
/// asked, and only then took its leave.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_after_violation_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Sent { ps, .. } && says_no_error(ps),
        bound_since_asked(h, cfg, l, n),
    ensures
        !closes_timely(h, cfg, l),
{
    hide(dgram_timely);
    if closes_timely(h, cfg, l) {
        lemma_never_quiet_once(h, cfg, l, n);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_never_quiet_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Sent { ps, .. } && says_no_error(ps),
        bound_since_asked(h, cfg, l, n),
        closes_quiet(h, cfg, l),
    ensures false,
{
    assert(quiet_once(h, cfg, l, l.acts.take(n))) by {
        reveal(closes_quiet);
    }
    lemma_bound_never_once(h, cfg, l, n);
}

#[verifier::spinoff_prover]
proof fn lemma_bound_never_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n <= l.acts.len(),
        bound_since_asked(h, cfg, l, n),
        quiet_once(h, cfg, l, l.acts.take(n)),
    ensures false,
{
    hide(must_close);
    reveal(quiet_once);
    reveal(bound_since_asked);
    let a = l.acts.take(n);
    let (k, t) = choose|k: int, t: int| 0 <= t < k <= a.len() && (#[trigger] a[t] matches Act::Tick { at } && stopped(h, at)) && !must_close(h, cfg, l,
        #[trigger] a.take(k));
    assert(a[t] == l.acts[t]);
    assert(a.take(k) =~= l.acts.take(k));
    assert(must_close(h, cfg, l, l.acts.take(k)));
}

/// A life that is `life_ok`, and says H3_NO_ERROR only as `closes_quiet` lets it, closes for a violation at once, or with its code.
#[verifier::spinoff_prover]
pub proof fn lemma_life_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
        closes_quiet(h, cfg, l),
    ensures
        closes_timely(h, cfg, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_timely(
        h, cfg, l, l.acts.take(n), ps)) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies (#[trigger] ps[j].frames[i] matches
                SpecFrame::ConnectionClose { app, error_code, .. } ==> close_timely(h, cfg, l, a, ps[j].kind, app, error_code)) by {
                lemma_one_timely(h, cfg, l, a, at, ps, gens, j, i);
            }
        }
    }
}

} // verus!

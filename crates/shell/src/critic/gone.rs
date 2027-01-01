//! What `master::gone_known` refuses (E5, RFC 9000 §10): the state of a connection that is alive dropped in silence. And two histories it
//! takes: the connection that was idle too long, and the one that had closed.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use vstd::prelude::*;

use crate::critic::get::calm::*;
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::lost::waited;
use crate::critic::get::run::*;
use crate::master::*;
use crate::theorem::*;

verus! {

/// After the acts `a`, the last of them an open connection's, none of the grounds: nobody closed it, its time is not up, its client is
/// where it was and has shown that it is there, and it has packet numbers and connection IDs left.
pub open spec fn well_alive(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& a.len() > 0 && live_act(a.last()) && !times_up(h, cfg, l, a)
    &&& closed_by_us(h, a) is None && last_close(frames_in(h, a)) is None
    &&& !token_came(h, a, at) && !told_retire(a) && !asked_ever(h, a) && !asked_path(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
    &&& !unproved(a) && !moved_about(h, l)
}

/// Such a connection was dropped: the server cannot say why.
pub proof fn lemma_dropped_alive_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int)
    requires
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        well_alive(h, cfg, ls[j], ls[j].acts.drop_last(), at),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (l, a) = (ls[j], ls[j].acts.drop_last());
    assert(!gone_known(h, cfg, l)) by {
        reveal(gone_for);
        reveal(gone_else);
        reveal(failed_shut);
        reveal(end_told);
        assert forall|n: int| !#[trigger] timed_out_at(h, cfg, l, a, n) by {
            if timed_out_at(h, cfg, l, a, n) {
                if n < a.len() {
                    assert(live_act(a[a.len() - 1]));
                    assert(works_on(a, n));
                }
                assert(a.take(n) =~= a);
            }
        }
    }
}

/// A token in a datagram before one whose packet the connection then took reset nothing (RFC 9000 §10.3.1: the token is matched against a
/// datagram that cannot be processed as a packet, of a token the endpoint knows then): `end_told` has it, and a close that never went is not
/// excused by it (`end_told_late`).
pub proof fn lemma_stale_token_rejects(h: Seq<Ev>, a: Seq<Act>, at: int, z: int)
    requires
        token_came(h, a, at),
        0 <= z < a.len() && a[z] is Opened,
        forall|n: int, i: int| #![trigger h[n], frames_in(h, a)[i]]
            0 <= n < at && n < h.len() && h[n] is Recv && 0 <= i < frames_in(h, a).len() && (frames_in(h, a)[i].f matches SpecFrame::NewConnectionId {
                reset_token,
                ..
            } && ev_data(h[n]).len() >= 16 && ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int) == reset_token)
                ==> n < a[z]->Opened_at,
        closed_by_us(h, a) is None && last_close(frames_in(h, a)) is None,
        !told_retire(a) && !asked_path(h, a),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k),
    ensures
        end_told(h, a, at),
        !end_told_late(h, a, at),
{
    reveal(end_told);
    reveal(end_told_late);
    if token_late(h, a, at) {
        let (n, i) = choose|n: int, i: int| #![trigger h[n], frames_in(h, a)[i]]
            0 <= n < at && n < h.len() && h[n] is Recv && 0 <= i < frames_in(h, a).len() && (frames_in(h, a)[i].f matches SpecFrame::NewConnectionId {
                reset_token,
                ..
            } && ev_data(h[n]).len() >= 16 && ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int) == reset_token)
                && forall|y: int| 0 <= y < a.len() ==> ((#[trigger] a[y]) matches Act::Opened { at: o, .. } ==> o <= n);
        assert(a[z] is Opened);
        assert(a[z]->Opened_at <= n);
    }
}

/// The good run whose client falls silent: dropped once it had been idle.
pub proof fn lemma_good_gone(r: Run)
    requires
        good_run(r),
        waited(r),
    ensures
        gone_known(hist(r), r.cfg, life(r)),
        gone_waited(hist(r), r.cfg, life(r)),
        gone_kept(hist(r), r.cfg, life(r)),
        gone_took(hist(r), r.cfg, life(r)),
{
    let (h, l) = (hist(r), life(r));
    lemma_event(r);
    if r.idle {
        let a = upto(r, 16);
        crate::critic::get::idle::lemma_idle_over(r);
        assert(l.acts.drop_last() =~= a);
        lemma_when(r, 16);
        crate::critic::get::lost::lemma_first_pto(r);
        lemma_idle_up(h, r.cfg, l, a);
    }
}

/// The good run cut short: its server drops the connection right after the response, with nothing said.
pub open spec fn hasty(r: Run) -> Life {
    Life { acts: upto(r, 14).push(Act::Gone { at: hist(r).len() as int }), ..life(r) }
}

proof fn lemma_count_len(xs: Seq<Pkt>, k: PacketKind)
    ensures
        count_of(xs, k) <= xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_count_len(xs.drop_last(), k);
    }
}

/// Its client was where it was, and had shown that it is there.
#[verifier::spinoff_prover]
proof fn lemma_hasty_place(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        !unproved(upto(r, 14)),
        !moved_about(hist(r), hasty(r)),
{
    let (h, l, a) = (hist(r), hasty(r), upto(r, 14));
    lemma_event(r);
    assert(!unproved(a)) by {
        assert(a[4] == act(r, 4) && a[8] == act(r, 8));
        assert(a[4] is Opened && a[8] is Opened);
    }
    assert(!moved_about(h, l)) by {
        assert forall|m: int| 0 <= m < h.len() && #[trigger] h[m] is Recv implies ev_peer(h[m]) == r.from by {
            assert(h[m] == event(r, m));
        }
    }
}

/// Such a server is refused: `lemma_dropped_alive_rejects` is about a history there is.
#[verifier::spinoff_prover]
pub proof fn lemma_hasty_rejects(r: Run)
    requires
        calm_run(r),
        r.short,
        r.t3 < u64::MAX,
    ensures
        well_alive(hist(r), r.cfg, hasty(r), upto(r, 14), hist(r).len() as int),
        !accounts_proved(hist(r), r.cfg, Seq::empty().push(hasty(r))),
{
    let (h, l, a) = (hist(r), hasty(r), upto(r, 14));
    let at = h.len() as int;
    lemma_event(r);
    assert(a.last() == act(r, 13));
    assert(live_act(a.last())) by {
        let ps = act(r, 13)->Sent_ps;
        assert(ps[0] == o_resp(r));
        assert(!(ps[0].frames[0] is ConnectionClose));
    }
    lemma_when(r, 14);
    lemma_hasty_time(r);
    lemma_hasty_frames(r);
    lemma_hasty_place(r);
    let ls = Seq::<Life>::empty().push(l);
    assert(ls[0] == l && l.acts.drop_last() =~= a);
    lemma_dropped_alive_rejects(h, r.cfg, ls, 0, at);
}

proof fn lemma_hasty_time(r: Run)
    requires
        calm_run(r),
        r.short,
        r.t3 < u64::MAX,
    ensures
        !times_up(hist(r), r.cfg, hasty(r), upto(r, 14)),
{
    let (h, a) = (hist(r), upto(r, 14));
    lemma_when(r, 14);
    lemma_upto(r, 14);
    crate::critic::get::asleep::lemma_active(r);
    assert(act(r, 14) is Counted);
    assert(last_active(h, upto(r, 15)) == last_active(h, a));
    assert(time_of(h, a) == r.t3);
    crate::critic::get::state::lemma_complete(r, 14);
    assert(hs_complete(h, r.cfg, hasty(r), a)) by {
        crate::strip::lemma_blind_tls(h, r.cfg, life(r), life(r), a);
        crate::strip::lemma_blind_tls(h, r.cfg, hasty(r), life(r), a);
    }
}

proof fn lemma_hasty_frames(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        ({
            let (h, a, at) = (hist(r), upto(r, 14), hist(r).len() as int);
            &&& closed_by_us(h, a) is None && last_close(frames_in(h, a)) is None
            &&& !token_came(h, a, at) && !told_retire(a) && !asked_ever(h, a) && !asked_path(h, a)
            &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
        }),
{
    let (h, a) = (hist(r), upto(r, 14));
    crate::critic::get::state::lemma_still_open(r, 14);
    lemma_hasty_logs(r);
    lemma_packets(r, 14);
    assert forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k) by {
        lemma_count_len(pkts(h, a), k);
    }
}

/// No retirement asked for, no reset token given, no path challenged.
#[verifier::spinoff_prover]
proof fn lemma_hasty_logs(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        ({
            let (h, a, at) = (hist(r), upto(r, 14), hist(r).len() as int);
            !token_came(h, a, at) && !told_retire(a) && !asked_ever(h, a) && !asked_path(h, a)
        }),
{
    lemma_got(r, 14);
    lemma_sent(r, 14);
    let (h, a) = (hist(r), upto(r, 14));
    if told_retire(a) {
        let n = choose|n: int| #[trigger] retires_at(a, n);
        lemma_retire_frame(h, a, n);
    }
    if asked_path(h, a) {
        let (i, d, x) = choose|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_open(h, a, i, d, x);
        crate::asked_from::lemma_asks_frame(h, a, i, d, x);
    }
}

/// What a packet opened said is among the frames received.
proof fn lemma_retire_frame(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        retires_at(a, n),
    ensures
        exists|i: int| 0 <= i < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[i]).f is NewConnectionId,
    decreases a.len(),
{
    let (f0, f1) = (frames_in(h, a.drop_last()), frames_in(h, a));
    if n == a.len() - 1 {
        let p = a[n]->Opened_p;
        let i = choose|i: int| 0 <= i < p.frames.len() && ((#[trigger] p.frames[i]) matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to > 0);
        assert(f1[f0.len() as int + i].f == p.frames[i]);
    } else {
        assert(a.drop_last()[n] == a[n]);
        lemma_retire_frame(h, a.drop_last(), n);
        let i = choose|i: int| 0 <= i < f0.len() && (#[trigger] f0[i]).f is NewConnectionId;
        assert(f1[i] == f0[i]);
    }
}

/// A server that goes on opening packets after the client had it retire connection IDs has not lost the last of them: that is no excuse any more
/// (docs/areas/cl-received.md, e4-end-wide).
pub proof fn lemma_retired_long_ago_rejects(a: Seq<Act>, m: int)
    requires
        0 <= m < a.len() && a[m] is Opened,
        !retires_at(a, m),
        forall|k: int| m < k < a.len() ==> !((#[trigger] a[k]) is Opened),
    ensures
        !told_retire(a),
{
    assert forall|n: int| #[trigger] retires_at(a, n) implies exists|k: int| n < k < a.len() && (#[trigger] a[k]) is Opened by {
        assert(a[n] is Opened);
        assert(a[m] is Opened);
    }
}

/// Every PATH_CHALLENGE was answered, and no two addresses were sent the same data: that we asked once excuses no silence any more
/// (docs/areas/cl-received.md, e4-end-wide).
pub proof fn lemma_answered_path_rejects(h: Seq<Ev>, a: Seq<Act>)
    requires
        forall|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_at(h, a, i, d, x) ==> answered_since(a, i, d) && !asks_else(h, a, d, x),
    ensures
        !asked_path(h, a),
{
    assert forall|i: int, d: Seq<u8>, x: Addr| !#[trigger] asks_open(h, a, i, d, x) by {
        if asks_at(h, a, i, d, x) {
            assert(answered_since(a, i, d) && !asks_else(h, a, d, x));
        }
    }
}

/// Of a connection to one address the server may not say less than the whole idle timeout, three probe timeouts at least:
/// dropped earlier, with no other ground, the history is refused.
pub proof fn lemma_dropped_early_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: Addr)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        !gone_else(h, ls[j].acts.drop_last(), at) && !failed_shut(h, cfg, ls[j], ls[j].acts.drop_last()),
        forall|n: int| !#[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!gone_waited(h, cfg, ls[j]));
}

/// `gone_ok`'s idle ground is one of `times_up` and of `waited_at`.
pub proof fn lemma_idle_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        idle_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a),
    ensures
        forall|at: int| #[trigger] gone_for(h, cfg, l, a, at),
        waited_at(h, cfg, l, a, a.len() as int),
{
    reveal(gone_for);
    assert(a.take(a.len() as int) =~= a);
    assert(timed_out_at(h, cfg, l, a, a.len() as int));
}

/// The connection sent its CONNECTION_CLOSE in act `n`.
pub proof fn lemma_closed_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n < l.acts.len() - 1,
        l.acts[n] matches Act::Sent { ps, .. } && last_close(frames_of(0, arbitrary(), ps)) is Some,
    ensures
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
{
    reveal(gone_for);
    reveal(gone_else);
        reveal(end_told);
    let a = l.acts.drop_last();
    assert(closed_by_us(h, a.take(n + 1)) is Some) by {
        assert(a.take(n + 1).last() == l.acts[n]);
    }
    lemma_closed_stays(h, a, n + 1);
}

proof fn lemma_closed_stays(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        closed_by_us(h, a.take(n)) is Some,
    ensures
        closed_by_us(h, a) is Some,
    decreases a.len() - n,
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        assert(a.take(n + 1).drop_last() =~= a.take(n));
        lemma_closed_stays(h, a, n + 1);
    }
}

// ---- How long a connection that ended by itself is kept (`gone_kept`).

/// All that the connection sent was its close: it did not work after its first packets, and what it does then `gone_kept` leaves open.
pub proof fn lemma_close_alone(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Sent ==> only_closes(l.acts[i]->Sent_ps),
    ensures
        gone_kept(h, cfg, l),
{
    if l.acts.len() > 0 {
        let a = l.acts.drop_last();
        assert forall|s: int| !#[trigger] spoke_last(a, s) by {
            if spoke_last(a, s) {
                assert(a[s] == l.acts[s]);
            }
        }
    }
}

/// No packet was opened after the first: `gone_took` says nothing of the connection.
pub proof fn lemma_took_none(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int| 0 < i < l.acts.len() ==> !((#[trigger] l.acts[i]) is Opened),
    ensures
        gone_took(h, cfg, l),
{
    if l.acts.len() > 0 {
        let a = l.acts.drop_last();
        assert forall|s: int| !#[trigger] took_last(a, s) by {
            if took_last(a, s) {
                assert(a[s] == l.acts[s]);
            }
        }
    }
}

/// From after act `s` of `a` the server let less than three probe timeouts pass to the drop, whichever time it calls the end; or its close went
/// later than that.
pub open spec fn none_lasts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    forall|n: int| s < n <= a.len() ==> {
        ||| time_of(h, a) < time_of(h, #[trigger] a.take(n)) + kept_for(h, cfg, l, a.take(n), false)
        ||| !unproved(a) && exists|i: int| n <= i < a.len() && (#[trigger] a[i]) is Sent && closed_by_us(h, a.take(i)) is None && time_of(h, a.take(i))
            != time_of(h, a.take(n))
    }
}

/// So it did after the last word of an open connection.
pub open spec fn kept_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    spoke_last(a, s) && none_lasts(h, cfg, l, a, s)
}

/// So it did after the last packet it took, by the period that begins there too; and the client did not have it retire a connection ID.
pub open spec fn took_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    &&& took_last(a, s) && !asks_retire(a[s])
    &&& time_of(h, a) < time_of(h, a.take(s + 1)) + ended_for(h, cfg, l, a.take(s + 1), false)
    &&& none_lasts(h, cfg, l, a, s)
}

proof fn lemma_none_lasts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int)
    requires
        0 <= s < a.len() && live_act(a[s]),
        none_lasts(h, cfg, l, a, s),
    ensures
        forall|n: int| !#[trigger] lasted_at(h, cfg, l, a, n),
{
    assert forall|n: int| !#[trigger] lasted_at(h, cfg, l, a, n) by {
        if lasted_at(h, cfg, l, a, n) {
            if n <= s {
                assert(live_act(a[s]));
                assert(works_on(a, n));
            }
        }
    }
}

/// A connection to one address that ended for the last packet it took, the first of its datagram, and was forgotten sooner than three probe timeouts
/// after: with none of the other grounds the history is refused.
pub proof fn lemma_took_soon_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: Addr, s: int)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        took_short(h, cfg, ls[j], ls[j].acts.drop_last(), s),
        forall|n: int| !#[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        ({
            let a = ls[j].acts.drop_last();
            &&& !asked_ever(h, a)
            &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
        }),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.drop_last();
    lemma_none_lasts(h, cfg, ls[j], a, s);
    assert(took_last(a, s) && !lasted_for(h, cfg, ls[j], a, s + 1));
    assert(!gone_took(h, cfg, ls[j]));
}

/// MM-185: a connection to one address that closed by itself and was forgotten sooner: with none of the other grounds the history is refused, though
/// its close is there (`gone_known` asks no more than that).
pub proof fn lemma_forgot_soon_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: Addr, s: int)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        kept_short(h, cfg, ls[j], ls[j].acts.drop_last(), s),
        forall|n: int| !#[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        ({
            let a = ls[j].acts.drop_last();
            &&& !asked_ever(h, a)
            &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
        }),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.drop_last();
    lemma_none_lasts(h, cfg, ls[j], a, s);
    assert(!gone_kept(h, cfg, ls[j]));
}

/// Many packets sent excuse nothing while `errors::spent` does not say the numbers are used up: with none of the other grounds the
/// history is refused, however many went.
pub proof fn lemma_forgot_numbered_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: Addr, s: int)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        kept_short(h, cfg, ls[j], ls[j].acts.drop_last(), s),
        forall|n: int| !#[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        !asked_ever(h, ls[j].acts.drop_last()),
        !spent(h, cfg, ls[j], ls[j].acts.drop_last()),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.drop_last();
    lemma_none_lasts(h, cfg, ls[j], a, s);
    assert(!gone_kept(h, cfg, ls[j]));
}

/// The same with the client's reset token at the end of a datagram: that was a ground to forget the connection at once, and is none. A reset begins
/// the draining period (RFC 9000 §10.3.1), or leaves the end of the one there is where it was (§10.2.2).
pub proof fn lemma_forgot_at_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: Addr, s: int)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        token_came(h, ls[j].acts.drop_last(), at),
        kept_short(h, cfg, ls[j], ls[j].acts.drop_last(), s) || took_short(h, cfg, ls[j], ls[j].acts.drop_last(), s),
        forall|n: int| !#[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        !asked_ever(h, ls[j].acts.drop_last()),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, ls[j].acts.drop_last()), k) < spent_count(k),
    ensures
        !recovery_proved(h, cfg, ls),
{
    if kept_short(h, cfg, ls[j], ls[j].acts.drop_last(), s) {
        lemma_forgot_soon_rejects(h, cfg, ls, j, at, x, s);
    } else {
        lemma_took_soon_rejects(h, cfg, ls, j, at, x, s);
    }
}

/// There is such a history: the good run whose server forgets the connection right after the response.
#[verifier::spinoff_prover]
pub proof fn lemma_hasty_kept_rejects(r: Run)
    requires
        calm_run(r),
        r.short,
        r.t3 < u64::MAX,
    ensures
        !gone_kept(hist(r), r.cfg, hasty(r)),
{
    let (h, l, a) = (hist(r), hasty(r), upto(r, 14));
    assert(l.acts.drop_last() =~= a);
    lemma_hasty_rejects(r);
    assert(a.last() == act(r, 13) && a[13] == a.last() && a.len() == 14);
    assert(spoke_last(a, 13));
    assert(a.take(14) =~= a);
    assert forall|n: int| !#[trigger] lasted_at(h, r.cfg, l, a, n) by {
        lemma_last_lasts(h, r.cfg, l, a, n);
    }
    assert forall|n: int| !#[trigger] waited_at(h, r.cfg, l, a, n) by {
        lemma_last_waits(h, r.cfg, l, a, n);
    }
}

/// The wait from act `n` is over neither before a connection's last act, a live one, nor right after it.
proof fn lemma_last_lasts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        a.len() > 0 && live_act(a.last()),
    ensures
        !lasted_at(h, cfg, l, a, n),
{
    hide(kept_for);
    assert(a.take(a.len() as int) =~= a);
    lemma_kept_some(h, cfg, l, a);
    if 0 <= n < a.len() {
        assert(live_act(a[a.len() - 1]));
        assert(works_on(a, n));
    }
}

/// Nor is its idle or handshake time, when it is not up.
#[verifier::spinoff_prover]
proof fn lemma_last_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        a.len() > 0 && live_act(a.last()),
        !times_up(h, cfg, l, a),
    ensures
        !waited_at(h, cfg, l, a, n),
{
    hide(times_up);
    hide(idle_end);
    hide(hs_complete);
    if waited_at(h, cfg, l, a, n) {
        if n < a.len() {
            assert(live_act(a[a.len() - 1]));
            assert(works_on(a, n));
        }
        lemma_waited_up(h, cfg, l, a);
    }
}

/// Three probe timeouts are some time.
proof fn lemma_kept_some(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        kept_for(h, cfg, l, a, false) > 0,
{
}

/// What waited in full had its time up.
proof fn lemma_waited_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        waited_at(h, cfg, l, a, a.len() as int),
    ensures
        times_up(h, cfg, l, a),
{
    assert(a.take(a.len() as int) =~= a);
}

} // verus!

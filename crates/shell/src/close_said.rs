//! `master::close_ok` of every CONNECTION_CLOSE sent (master clause D): a reason an RFC gives, not passed over a violation, and the reason given
//! before. The reason is `closes_known`'s; that nothing was passed over is `timely::all_prompt`; that it is the one given before is
//! `close_last`, and where an APPLICATION_ERROR stands for a code of HTTP/3's (RFC 9000 §10.2.3), `codes_said`: the connection recorded one
//! code, and each close it sent has that. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::blind_timely::{lemma_strip_shut, lemma_timely_same};
use crate::exact::lives_are;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::strip::*;
use crate::theorem::*;
use crate::timely::all_prompt;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::close_frame_spec;
use quic::codes::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// If we closed for HTTP/3 by the acts `a`, then with code `y`.
#[verifier::opaque]
pub open spec fn code_kept(h: Seq<Ev>, a: Seq<Act>, y: u64) -> bool {
    closed_by_us(h, a) matches Some(z) ==> (z.0 ==> z.1 == y)
}

/// We did not close for HTTP/3 by the acts `a`.
#[verifier::opaque]
pub open spec fn none_app(h: Seq<Ev>, a: Seq<Act>) -> bool {
    closed_by_us(h, a) matches Some(z) ==> !z.0
}

/// An APPLICATION_ERROR stands for a code of HTTP/3's that is the one of every close before it.
#[verifier::opaque]
pub open spec fn code_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    !app && c == APPLICATION_ERROR ==> broken(h, cfg, l, a, false, c) && none_app(h, a) || exists|y: u64| #[trigger] app_known(h, cfg, l, a, y) && code_kept(h, a, y)
}

/// Of each close among `ps`.
#[verifier::opaque]
pub open spec fn dgram_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> (#[trigger] ps[j].frames[i] matches SpecFrame::ConnectionClose { app, error_code, .. }
        ==> code_said(h, cfg, l, a, app, error_code))
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn codes_said(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_said(h, cfg, l, l.acts.take(n), ps))
}

// =====================================================================================================================
// The code recorded
// =====================================================================================================================

/// The last close among the frames of `ps` is one of them.
pub proof fn lemma_last_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>) -> (r: (int, int))
    requires
        last_close(frames_of(now, to, ps)) is Some,
    ensures
        0 <= r.0 < ps.len() && 0 <= r.1 < ps[r.0].frames.len(),
        ps[r.0].frames[r.1] matches SpecFrame::ConnectionClose { app, error_code, .. } && last_close(frames_of(now, to, ps)) == Some((app, error_code)),
    decreases ps.len(),
{
    let fs = frames_of(now, to, ps);
    let i = lemma_last_at(fs);
    let r = frames_of(now, to, ps.drop_last());
    if i < r.len() {
        lemma_last_take(fs, r.len() as int);
        assert(fs.take(r.len() as int) =~= r);
        lemma_last_of(now, to, ps.drop_last())
    } else {
        (ps.len() - 1, i - r.len())
    }
}

/// Where it is, and that none is behind it.
proof fn lemma_last_at(fs: Seq<Fr>) -> (i: int)
    requires
        last_close(fs) is Some,
    ensures
        0 <= i < fs.len(),
        fs[i].f matches SpecFrame::ConnectionClose { app, error_code, .. } && last_close(fs) == Some((app, error_code)),
        forall|j: int| i < j < fs.len() ==> !((#[trigger] fs[j]).f is ConnectionClose),
    decreases fs.len(),
{
    if fs.last().f is ConnectionClose {
        fs.len() - 1
    } else {
        let i = lemma_last_at(fs.drop_last());
        assert forall|j: int| i < j < fs.len() implies !((#[trigger] fs[j]).f is ConnectionClose) by {
            if j < fs.len() - 1 {
                assert(fs.drop_last()[j] == fs[j]);
            }
        }
        i
    }
}

/// No close behind the first `n`.
pub proof fn lemma_last_take(fs: Seq<Fr>, n: int)
    requires
        0 <= n <= fs.len(),
        forall|j: int| n <= j < fs.len() ==> !((#[trigger] fs[j]).f is ConnectionClose),
    ensures
        last_close(fs) == last_close(fs.take(n)),
    decreases fs.len(),
{
    if n < fs.len() {
        lemma_last_take(fs.drop_last(), n);
        assert(fs.drop_last().take(n) =~= fs.take(n));
        assert(!(fs[fs.len() - 1].f is ConnectionClose));
    } else {
        assert(fs.take(n) =~= fs);
    }
}

/// The datagram that closed first.
#[verifier::spinoff_prover]
pub proof fn lemma_first_shut(h: Seq<Ev>, a: Seq<Act>) -> (r: (int, int, int))
    requires
        closed_by_us(h, a) is Some,
    ensures
        0 <= r.0 < a.len() && a[r.0] is Sent && 0 <= r.1 < a[r.0]->Sent_ps.len() && 0 <= r.2 < a[r.0]->Sent_ps[r.1].frames.len(),
        a[r.0]->Sent_ps[r.1].frames[r.2] matches SpecFrame::ConnectionClose { app, error_code, .. } && closed_by_us(h, a) == Some((app, error_code)),
    decreases a.len(),
{
    if closed_by_us(h, a.drop_last()) is Some {
        lemma_first_shut(h, a.drop_last())
    } else {
        let (j, i) = lemma_last_of(0, arbitrary(), a.last()->Sent_ps);
        (a.len() - 1, j, i)
    }
}

/// The connection `v` recorded a close and every close of `a`: they have its code.
#[verifier::spinoff_prover]
pub proof fn lemma_code_kept(h: Seq<Ev>, a: Seq<Act>, v: SpecConn)
    requires
        shut_by(sents(a), v),
        v.v_close_spec() is Some,
    ensures
        (v.v_close_spec()->0).0 ==> code_kept(h, a, (v.v_close_spec()->0).1),
        !(v.v_close_spec()->0).0 ==> none_app(h, a),
{
    reveal(none_app);
    reveal(code_kept);
    if closed_by_us(h, a) is Some {
        let (n, j, i) = lemma_first_shut(h, a);
        let ps = a[n]->Sent_ps;
        lemma_sent_place(a, n);
        assert(recorded(ps, v)) by {
            reveal(shut_by);
            assert(recorded(sents(a)[sents(a.take(n)).len() as int], v));
        }
        assert(ps[j].frames[i] is ConnectionClose);
    }
}

// =====================================================================================================================
// The whole life
// =====================================================================================================================

proof fn lemma_kept_same(h: Seq<Ev>, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, y: u64)
    requires
        alike(l, m, a, b),
    ensures
        code_kept(h, a, y) == code_kept(h, b, y),
        none_app(h, a) == none_app(h, b),
{
    lemma_strip_shut(h, a);
    lemma_strip_shut(h, b);
    reveal(code_kept);
    reveal(none_app);
}

#[verifier::spinoff_prover]
proof fn lemma_said_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        code_said(h, cfg, l, a, app, c),
    ensures
        code_said(h, cfg, m, b, app, c),
{
    reveal(code_said);
    if !app && c == APPLICATION_ERROR {
        if broken(h, cfg, l, a, false, c) && none_app(h, a) {
            lemma_broken(h, cfg, l, m, a, b, false, c);
            lemma_kept_same(h, l, m, a, b, c);
        } else {
            let y = choose|y: u64| #[trigger] app_known(h, cfg, l, a, y) && code_kept(h, a, y);
            lemma_app_known(h, cfg, l, m, a, b, y);
            lemma_kept_same(h, l, m, a, b, y);
        }
    }
}

/// The same life with loss recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_said_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        codes_said(h, cfg, l),
        all_prompt(h, cfg, l),
    ensures
        codes_said(h, cfg, m),
        all_prompt(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_said(h, cfg, m, m.acts.take(i), ps)
        && closed_promptly(h, cfg, m, m.acts.take(i))) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(closed_promptly(h, cfg, l, a)) by { reveal(all_prompt) }
            lemma_timely_same(h, cfg, l, m, a, b);
            assert(dgram_said(h, cfg, l, a, ps)) by { reveal(codes_said) }
            reveal(dgram_said);
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies (#[trigger] ps[j].frames[x] matches
                SpecFrame::ConnectionClose { app, error_code, .. } ==> code_said(h, cfg, m, b, app, error_code)) by {
                if let SpecFrame::ConnectionClose { app, error_code, .. } = ps[j].frames[x] {
                    lemma_said_same(h, cfg, l, m, a, b, app, error_code);
                }
            }
        }
    }
    reveal(codes_said);
    reveal(all_prompt);
}

// =====================================================================================================================
// `close_ok`
// =====================================================================================================================

/// The code `c` agrees with the close sent before, if one was.
pub open spec fn close_agrees(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    closed_by_us(h, a) matches Some(z) ==> {
        ||| z == (app, c)
        ||| z.0 && !app && !(k is OneRtt) && c == APPLICATION_ERROR
        ||| !z.0 && app && z.1 == APPLICATION_ERROR
    }
}

pub proof fn lemma_none_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        !may_close(h, cfg, l, a, false, APPLICATION_ERROR),
{
}

proof fn lemma_known_arms(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: u64)
    requires
        app_known(h, cfg, l, a, y),
    ensures
        broken(h, cfg, l, a, true, y) || may_close(h, cfg, l, a, true, y),
{
}

proof fn lemma_prompt_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, y: u64)
    requires
        closed_promptly(h, cfg, l, a),
    ensures
        not_milder(h, cfg, l, a, app, y),
{
}

/// `reason_ok`, by name.
#[verifier::opaque]
spec fn reason_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    reason_ok(h, cfg, l, a, app, c)
}

#[verifier::spinoff_prover]
proof fn lemma_reason_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64)
    requires
        broken(h, cfg, l, a, app, c) || may_close(h, cfg, l, a, app, c) || closed_by_them(h, a) && !app && c == NO_ERROR,
        not_milder(h, cfg, l, a, app, c),
        closed_by_us(h, a) matches Some(z) ==> z == (app, c) || !z.0 && z.1 == APPLICATION_ERROR && app,
    ensures
        reason_fine(h, cfg, l, a, app, c),
{
    reveal(reason_fine);
}

/// The arms of `close_known` but the last.
#[verifier::opaque]
spec fn known_plain(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    broken(h, cfg, l, a, app, c) || may_close(h, cfg, l, a, app, c) || closed_by_them(h, a) && !app && c == NO_ERROR
}

#[verifier::spinoff_prover]
proof fn lemma_split_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        close_known(h, cfg, l, a, k, app, c),
    ensures
        app ==> k is OneRtt,
        known_plain(h, cfg, l, a, app, c) || !app && !(k is OneRtt) && c == APPLICATION_ERROR,
{
    reveal(known_plain);
}

/// An APPLICATION_ERROR that is none of QUIC's own: the code of HTTP/3's behind it.
#[verifier::spinoff_prover]
proof fn lemma_split_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (y: u64)
    requires
        code_said(h, cfg, l, a, false, APPLICATION_ERROR),
        !(known_plain(h, cfg, l, a, false, APPLICATION_ERROR) && none_app(h, a)),
    ensures
        app_known(h, cfg, l, a, y) && code_kept(h, a, y),
{
    reveal(known_plain);
    reveal(code_said);
    choose|y: u64| #[trigger] app_known(h, cfg, l, a, y) && code_kept(h, a, y)
}

/// A close with the code that HTTP/3 or QUIC gave.
#[verifier::spinoff_prover]
proof fn lemma_plain_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        known_plain(h, cfg, l, a, app, c),
        closed_promptly(h, cfg, l, a),
        close_agrees(h, a, k, app, c),
        app || c != APPLICATION_ERROR || k is OneRtt || none_app(h, a),
    ensures
        reason_fine(h, cfg, l, a, app, c),
{
    reveal(known_plain);
    reveal(none_app);
    lemma_prompt_fine(h, cfg, l, a, app, c);
    lemma_reason_of(h, cfg, l, a, app, c);
}

#[verifier::spinoff_prover]
proof fn lemma_masked_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, y: u64)
    requires
        app_known(h, cfg, l, a, y),
        code_kept(h, a, y),
        closed_promptly(h, cfg, l, a),
        close_agrees(h, a, k, false, APPLICATION_ERROR),
    ensures
        reason_fine(h, cfg, l, a, true, y),
{
    reveal(code_kept);
    lemma_known_arms(h, cfg, l, a, y);
    lemma_prompt_fine(h, cfg, l, a, true, y);
    lemma_reason_of(h, cfg, l, a, true, y);
}

#[verifier::spinoff_prover]
proof fn lemma_ok_plain(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        reason_fine(h, cfg, l, a, app, c),
        app ==> k is OneRtt,
    ensures
        close_fine_at(h, cfg, l, a, k, app, c),
{
    reveal(reason_fine);
    reveal(close_fine_at);
}

#[verifier::spinoff_prover]
proof fn lemma_ok_masked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, y: u64)
    requires
        reason_fine(h, cfg, l, a, true, y),
        !(k is OneRtt),
    ensures
        close_fine_at(h, cfg, l, a, k, false, APPLICATION_ERROR),
{
    reveal(reason_fine);
    reveal(close_fine_at);
}

/// `close_ok`, by name.
#[verifier::opaque]
spec fn close_fine_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    close_ok(h, cfg, l, a, k, app, c)
}

/// One close.
#[verifier::spinoff_prover]
proof fn lemma_one_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        close_known(h, cfg, l, a, k, app, c),
        code_said(h, cfg, l, a, app, c),
        closed_promptly(h, cfg, l, a),
        close_agrees(h, a, k, app, c),
    ensures
        close_fine_at(h, cfg, l, a, k, app, c),
{
    lemma_split_known(h, cfg, l, a, k, app, c);
    if !app && c == APPLICATION_ERROR && !(k is OneRtt) && !(known_plain(h, cfg, l, a, app, c) && none_app(h, a)) {
        let y = lemma_split_said(h, cfg, l, a);
        lemma_masked_fine(h, cfg, l, a, k, y);
        lemma_ok_masked(h, cfg, l, a, k, y);
    } else {
        lemma_plain_fine(h, cfg, l, a, k, app, c);
        lemma_ok_plain(h, cfg, l, a, k, app, c);
    }
}

/// The closes of a life agree.
#[verifier::spinoff_prover]
proof fn lemma_agrees(h: Seq<Ev>, l: Life, n: int, j: int, i: int)
    requires
        close_last(l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
        l.acts[n]->Sent_ps[j].frames[i] is ConnectionClose,
    ensures
        l.acts[n]->Sent_ps[j].frames[i] matches SpecFrame::ConnectionClose { app, error_code, .. } && close_agrees(
            h, l.acts.take(n), l.acts[n]->Sent_ps[j].kind, app, error_code),
{
    let a = l.acts.take(n);
    if closed_by_us(h, a) is Some {
        let (u, m, x) = lemma_first_shut(h, a);
        assert(a[u] == l.acts[u]);
        let (ps, qs) = (l.acts[u]->Sent_ps, l.acts[n]->Sent_ps);
        assert(ps[m].frames[x] is ConnectionClose);
        assert(has_close(ps));
        assert(close_again(ps, qs));
        assert(same_close(ps[m].kind, ps[m].frames[x], qs[j].kind, qs[j].frames[i]));
    }
}

/// `close_ok` of frame `f`, if it is a close.
#[verifier::opaque]
pub open spec fn close_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, f: SpecFrame) -> bool {
    f matches SpecFrame::ConnectionClose { app, error_code, .. } ==> close_ok(h, cfg, l, a, k, app, error_code)
}

/// Of every frame the life sent.
#[verifier::opaque]
pub open spec fn closes_ok_all(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int, j: int, i: int| #![trigger l.acts[n]->Sent_ps[j].frames[i]]
        0 <= n < l.acts.len() && l.acts[n] is Sent && 0 <= j < l.acts[n]->Sent_ps.len() && 0 <= i < l.acts[n]->Sent_ps[j].frames.len()
            ==> close_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps[j].kind, l.acts[n]->Sent_ps[j].frames[i])
}

proof fn lemma_known_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int)
    requires
        closes_known(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        l.acts[n]->Sent_ps[j].frames[i] matches SpecFrame::ConnectionClose { app, error_code, .. } ==> close_known(
            h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps[j].kind, app, error_code),
{
    assert(dgram_closes(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps));
}

#[verifier::spinoff_prover]
proof fn lemma_frame_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int)
    requires
        closes_known(h, cfg, l),
        codes_said(h, cfg, l),
        all_prompt(h, cfg, l),
        close_last(l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        close_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps[j].kind, l.acts[n]->Sent_ps[j].frames[i]),
{
    reveal(close_fine);
    let (a, ps) = (l.acts.take(n), l.acts[n]->Sent_ps);
    if let SpecFrame::ConnectionClose { app, error_code, .. } = ps[j].frames[i] {
        lemma_agrees(h, l, n, j, i);
        lemma_known_frame(h, cfg, l, n, j, i);
        assert(dgram_said(h, cfg, l, a, ps)) by { reveal(codes_said) }
        assert(code_said(h, cfg, l, a, app, error_code)) by { reveal(dgram_said) }
        assert(closed_promptly(h, cfg, l, a)) by { reveal(all_prompt) }
        lemma_one_ok(h, cfg, l, a, ps[j].kind, app, error_code);
        reveal(close_fine_at);
    }
}

/// Every close of the lives of a run, in the life `m` with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_closes_ok_all(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, m: Life)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
        same_life(ls[j], m),
        closes_known(h, cfg, m),
        close_last(m),
    ensures
        closes_ok_all(h, cfg, m),
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::reasons::lemma_lift_reasons(h, cfg, run, units, ls, j);
    crate::timely::lemma_lift_timely(h, cfg, run, units, ls, j);
    lemma_said_whole(h, cfg, ls[j], m);
    reveal(closes_ok_all);
    assert forall|n: int, x: int, i: int| #![trigger m.acts[n]->Sent_ps[x].frames[i]]
        0 <= n < m.acts.len() && m.acts[n] is Sent && 0 <= x < m.acts[n]->Sent_ps.len() && 0 <= i < m.acts[n]->Sent_ps[x].frames.len()
            implies close_fine(h, cfg, m, m.acts.take(n), m.acts[n]->Sent_ps[x].kind, m.acts[n]->Sent_ps[x].frames[i]) by {
        lemma_frame_ok(h, cfg, m, n, x, i);
    }
}

/// Frame `i` of packet `j` of act `n`.
pub proof fn lemma_fine_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int)
    requires
        closes_ok_all(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        close_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps[j].kind, l.acts[n]->Sent_ps[j].frames[i]),
{
    reveal(closes_ok_all);
}

/// What must close the connection must end it: the streams that HTTP/3 reads are requests and the client's own.
#[verifier::spinoff_prover]
pub proof fn lemma_close_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        reads_heard(h, l),
        0 <= n <= l.acts.len(),
        must_close(h, cfg, l, l.acts.take(n)),
    ensures
        must_end(h, cfg, l, l.acts.take(n)),
{
    lemma_reads_even(h, l, n);
    if !must_end(h, cfg, l, l.acts.take(n)) {
        crate::timely::lemma_must_split(h, cfg, l, l.acts.take(n));
    }
}

/// HTTP/3 read of no stream that is the server's own.
#[verifier::spinoff_prover]
pub proof fn lemma_reads_even(h: Seq<Ev>, l: Life, n: int)
    requires
        reads_heard(h, l),
        0 <= n <= l.acts.len(),
    ensures
        forall|x: u64| x % 2 == 1 ==> #[trigger] h3_read(l.acts.take(n), x) == (0nat, false),
    decreases n,
{
    let a = l.acts.take(n);
    if n > 0 {
        lemma_reads_even(h, l, n - 1);
        assert(a.drop_last() =~= l.acts.take(n - 1));
        assert(a.last() == l.acts[n - 1]);
        assert forall|x: u64| x % 2 == 1 implies #[trigger] h3_read(a, x) == (0nat, false) by {
            assert(h3_read(l.acts.take(n - 1), x) == (0nat, false));
        }
    }
}

} // verus!

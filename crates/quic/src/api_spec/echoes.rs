//! RFC 9000 §8.2.2: how many PATH_CHALLENGEs a path has still to answer. `echoes_fed`: a call that sends nothing leaves it no more
//! than there were and came in the packets it processed on that path. `echoes_out`: a call that sends takes off each one it answers.
//! They compose, so the layers above can say of a run's own frames why a packet's challenges found no room (`refusals::dropped_for`).
//! The same calls and the challenges of our own (§8.2.3): one that is out was sent, and nothing answered it since (`asks_fed`, `asks_out`).
use vstd::prelude::*;

use super::conn_fed::{answers, trs_lawful};
use super::conn_paths::conn_paths_kept;
use super::conn_view::{RxPkt, SpecConn};
use super::conn_vocab::v_count_ch;
use super::path_heard::{frame_out, path_frames, paths_sent, paths_step, tr, tr_grew, tr_same, why_ok, PathWhy};
use super::path_run::{path_ran, run_may, val_may, val_run, val_step};
use crate::amp::AmpEv;
use crate::conn::{out_unanswered, challenges_in, data_views, known_path, owed_cap, owed_ch, path_took, paths_took, taken_frames};
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecPlain};
use crate::frame::SpecFrame;
use crate::path::SpecPath;
use crate::rfc_conn::marked_pkts;

verus! {

/// The PATH_CHALLENGE frames of the packets of `l` that came on path `q`.
pub open spec fn log_ch(l: Seq<RxPkt>, q: PathId) -> int
    decreases l.len(),
{
    if l.len() == 0 {
        0
    } else {
        log_ch(l.drop_last(), q) + if l.last().path == q { v_count_ch(l.last().p.frames) as int } else { 0 }
    }
}

/// The PATH_RESPONSE frames of `fs`.
pub open spec fn resp_n(fs: Seq<SpecFrame>) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        resp_n(fs.drop_last()) + if fs.last() is PathResponse { 1int } else { 0 }
    }
}

/// The PATH_RESPONSE frames that `r` sends on path `q`.
pub open spec fn resp_on(r: Option<SpecOutDatagram>, q: PathId) -> int {
    match r {
        Some(d) => if d.path == q { resp_n(path_frames(d)) } else { 0 },
        None => 0,
    }
}

/// The PATH_CHALLENGE with the data `d` that went out on path `q` waits for its answer.
pub open spec fn asked_out(c: SpecConn, q: PathId, d: [u8; 8]) -> bool {
    c.paths.paths.has(q) && crate::path::answers(c.paths.paths.path(q), d)
}

/// One with the same data waits on another path: an answer may have been that one's.
pub open spec fn asked_too(c: SpecConn, q: PathId, d: [u8; 8]) -> bool {
    exists|r: PathId| r != q && #[trigger] asked_out(c, r, d)
}

/// From `a` to `b` nothing was sent: a challenge that waits did so before, and no packet logged since answers it.
#[verifier::opaque]
pub open spec fn asks_fed(a: SpecConn, b: SpecConn) -> bool {
    &&& a.rx_log.is_prefix_of(b.rx_log)
    &&& forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(b, q, d) ==> asked_out(a, q, d)
    &&& forall|q: PathId, d: [u8; 8], k: int| #[trigger] asked_out(b, q, d) && a.rx_log.len() <= k < b.rx_log.len() && answers(#[trigger] b.rx_log[k], d@)
        ==> asked_too(a, q, d)
}

/// From `a` to `b` nothing came, and `r` was sent: a challenge that waits did so before, or went with `r`.
#[verifier::opaque]
pub open spec fn asks_out(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(b, q, d) ==> asked_out(a, q, d) || (r matches Some(x) && x.path == q && path_frames(x).contains(
        SpecFrame::PathChallenge(d@)))
}

/// From `a` to `b` nothing was sent, and a connection open after was open before: no path owes more than it did and came on it since.
#[verifier::opaque]
pub open spec fn echoes_fed(a: SpecConn, b: SpecConn) -> bool {
    b.v_phase_spec() is Open ==> {
        &&& a.v_phase_spec() is Open
        &&& forall|q: PathId| #[trigger] owed_ch(b, q) <= owed_ch(a, q) + log_ch(b.rx_log, q) - log_ch(a.rx_log, q)
        &&& asks_fed(a, b)
    }
}

/// From `a` to `b` nothing came, and `r` was sent: its answers are taken off.
#[verifier::opaque]
pub open spec fn echoes_out(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    &&& forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(r, q) <= owed_ch(a, q)
    &&& asks_out(a, b, r)
}

pub proof fn lemma_echoes_kept(a: SpecConn, b: SpecConn)
    requires
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        b.rx_log == a.rx_log,
        b.paths.paths == a.paths.paths,
    ensures
        echoes_fed(a, b),
{
    reveal(echoes_fed);
    reveal(asks_fed);
    assert forall|q: PathId| #[trigger] owed_ch(b, q) == owed_ch(a, q) by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(a, q);
        super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
    }
}

pub proof fn lemma_echoes_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        echoes_fed(a, b),
        echoes_fed(b, c),
    ensures
        echoes_fed(a, c),
{
    reveal(echoes_fed);
    if c.v_phase_spec() is Open {
        assert forall|q: PathId| #[trigger] owed_ch(c, q) <= owed_ch(a, q) + log_ch(c.rx_log, q) - log_ch(a.rx_log, q) by {
            assert(owed_ch(b, q) <= owed_ch(a, q) + log_ch(b.rx_log, q) - log_ch(a.rx_log, q));
        }
        lemma_asks_trans(a, b, c);
    }
}

proof fn lemma_asks_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        asks_fed(a, b),
        asks_fed(b, c),
    ensures
        asks_fed(a, c),
{
    reveal(asks_fed);
    let (la, lb, lc) = (a.rx_log, b.rx_log, c.rx_log);
    assert(lc.take(la.len() as int) =~= lb.take(la.len() as int));
    assert forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(c, q, d) implies asked_out(a, q, d) by {
        assert(asked_out(b, q, d));
    }
    assert forall|q: PathId, d: [u8; 8], k: int| #[trigger] asked_out(c, q, d) && la.len() <= k < lc.len() && answers(#[trigger] lc[k], d@) implies asked_too(
        a, q, d) by {
        assert(asked_out(b, q, d));
        if k < lb.len() {
            assert(lb[k] == lc[k]);
        } else {
            let r = choose|r: PathId| r != q && #[trigger] asked_out(b, r, d);
            assert(asked_out(a, r, d));
        }
    }
}

/// A call that sent nothing and took nothing in.
pub proof fn lemma_echoes_quiet(a: SpecConn, b: SpecConn)
    requires
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        b.rx_log == a.rx_log,
        echoes_out(a, b, None),
    ensures
        echoes_fed(a, b),
{
    reveal(echoes_fed);
    reveal(echoes_out);
    assert forall|q: PathId| #[trigger] owed_ch(b, q) <= owed_ch(a, q) by {
        assert(resp_on(None, q) == 0);
    }
    reveal(asks_fed);
    reveal(asks_out);
}

/// Paths that owe what they owed, and no answer sent.
pub proof fn lemma_echoes_still(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>)
    requires
        forall|q: PathId| #[trigger] b.paths.paths.has(q) ==> a.paths.paths.has(q) && b.paths.paths.path(q).responses == a.paths.paths.path(q).responses
            && b.paths.paths.path(q).challenge == a.paths.paths.path(q).challenge && b.paths.paths.path(q).owed == a.paths.paths.path(q).owed,
        r matches Some(d) ==> path_frames(d).len() == 0,
    ensures
        echoes_out(a, b, r),
{
    reveal(echoes_out);
    reveal(asks_out);
    assert forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(r, q) <= owed_ch(a, q) by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(a, q);
        super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
    }
}

// ---- What a received datagram adds.

proof fn lemma_log_ch_app(l: Seq<RxPkt>, m: Seq<RxPkt>, q: PathId)
    ensures
        log_ch(l + m, q) == log_ch(l, q) + log_ch(m, q),
    decreases m.len(),
{
    if m.len() == 0 {
        assert(l + m =~= l);
    } else {
        assert((l + m).drop_last() =~= l + m.drop_last());
        lemma_log_ch_app(l, m.drop_last(), q);
    }
}

proof fn lemma_ch_app(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        challenges_in(a + b).len() == challenges_in(a).len() + challenges_in(b).len(),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_ch_app(a, b.drop_last());
    }
}

proof fn lemma_ch_count(fs: Seq<SpecFrame>)
    ensures
        challenges_in(fs).len() == v_count_ch(fs),
    decreases fs.len(),
{
    super::conn_vocab::unfold::lemma_unfold_v_count_ch(fs);
    if fs.len() > 0 {
        lemma_ch_count(fs.drop_last());
    }
}

/// The challenges of the frames taken are those of the packets logged, all on `path`.
proof fn lemma_taken_ch(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, q: PathId)
    requires
        took.len() <= ps.len(),
    ensures
        log_ch(marked_pkts(path, now, sent, ps, took), q) == if q == path { challenges_in(taken_frames(ps, took)).len() as int } else { 0 },
    decreases took.len(),
{
    if took.len() > 0 {
        let (n, t) = (took.len() - 1, took.drop_last());
        lemma_taken_ch(path, now, sent, ps, t, q);
        if took.last() {
            let a = marked_pkts(path, now, sent, ps, t);
            let x = RxPkt { path, now, sent, p: ps[n] };
            assert(a.push(x).drop_last() =~= a);
            lemma_ch_app(taken_frames(ps, t), ps[n].frames);
            lemma_ch_count(ps[n].frames);
        }
    }
}

/// An answer in a packet logged is one of the frames taken.
proof fn lemma_taken_answer(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, k: int, d: Seq<u8>)
    requires
        took.len() <= ps.len(),
        0 <= k < marked_pkts(path, now, sent, ps, took).len(),
        answers(marked_pkts(path, now, sent, ps, took)[k], d),
    ensures
        taken_frames(ps, took).contains(SpecFrame::PathResponse(d)),
    decreases took.len(),
{
    let f = SpecFrame::PathResponse(d);
    if took.len() > 0 {
        let (n, t) = (took.len() - 1, took.drop_last());
        let a = marked_pkts(path, now, sent, ps, t);
        let g = taken_frames(ps, t);
        if k < a.len() {
            assert(marked_pkts(path, now, sent, ps, took)[k] == a[k]);
            lemma_taken_answer(path, now, sent, ps, t, k, d);
            let i = g.index_of(f);
            assert(taken_frames(ps, took)[i] == f);
        } else {
            let i = ps[n].frames.index_of(f);
            assert(taken_frames(ps, took)[g.len() + i] == f);
        }
    }
}

proof fn lemma_asks_took(a: SpecConn, b: SpecConn, path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() == ps.len(),
        paths_took(a.paths.paths, b.paths.paths, a.hs.hs_path, path, taken_frames(ps, took)),
        b.rx_log == a.rx_log + marked_pkts(path, now, sent, ps, took),
    ensures
        asks_fed(a, b),
{
    let (x, y, fs, hs) = (a.paths.paths, b.paths.paths, taken_frames(ps, took), a.hs.hs_path);
    assert(b.rx_log.take(a.rx_log.len() as int) =~= a.rx_log);
    assert forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(b, q, d) implies asked_out(a, q, d) by {
        crate::conn::lemma_out_before(x, y, hs, path, fs, q, d);
    }
    assert forall|q: PathId, d: [u8; 8], k: int| #[trigger] asked_out(b, q, d) && a.rx_log.len() <= k < b.rx_log.len() && answers(#[trigger] b.rx_log[k], d@)
        implies asked_too(a, q, d) by {
        lemma_taken_answer(path, now, sent, ps, took, k - a.rx_log.len(), d@);
        reveal(paths_took);
        reveal(out_unanswered);
        assert(y.has(q) && crate::path::answers(y.path(q), d));
        let r = choose|r: PathId| r != q && #[trigger] x.has(r) && crate::path::answers(x.path(r), d);
        assert(asked_out(a, r, d));
    }
    reveal(asks_fed);
}

pub proof fn lemma_echoes_took(a: SpecConn, b: SpecConn, path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() == ps.len(),
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && b.v_dgram_took(a, path, ps, took),
        b.rx_log == a.rx_log + marked_pkts(path, now, sent, ps, took),
    ensures
        echoes_fed(a, b),
{
    reveal(echoes_fed);
    if b.v_phase_spec() is Open {
        super::conn_vocab::unfold::lemma_unfold_v_dgram_took(b, a, path, ps, took);
        lemma_asks_took(a, b, path, now, sent, ps, took);
        reveal(paths_took);
        let (x, y, fs) = (a.paths.paths, b.paths.paths, taken_frames(ps, took));
        assert forall|q: PathId| #[trigger] owed_ch(b, q) <= owed_ch(a, q) + log_ch(b.rx_log, q) - log_ch(a.rx_log, q) by {
            super::conn_vocab::unfold::lemma_unfold_v_has_path(a, q);
            super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
            lemma_log_ch_app(a.rx_log, marked_pkts(path, now, sent, ps, took), q);
            lemma_taken_ch(path, now, sent, ps, took, q);
            if y.has(q) {
                let ch = if q == path { challenges_in(fs) } else { Seq::empty() };
                let (p, r) = (known_path(x, q), y.path(q));
                assert(path_took(p, r, ch, fs, q == a.hs.hs_path));
                assert(data_views(r.responses).len() == r.responses.len());
                assert(data_views(p.responses).len() == p.responses.len());
                assert(owed_cap(data_views(p.responses) + ch).len() <= p.responses.len() + ch.len());
            }
        }
    }
}

// ---- What a path's own history says it owes.

/// The answers among the events of `t` from `n` on.
pub open spec fn echoed_from(t: Seq<AmpEv>, n: int) -> int
    decreases t.len(),
{
    if t.len() <= n || t.len() == 0 {
        0
    } else {
        echoed_from(t.drop_last(), n) + if t.last() is Echoed { 1int } else { 0 }
    }
}

proof fn lemma_run_owes(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        run_may(u),
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Challenged),
    ensures
        val_run(u).responses.len() + echoed_from(u, t.len() as int) == val_run(t).responses.len(),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        lemma_run_owes(t, u.drop_last());
        assert(u.last() == u[u.len() - 1]);
        assert(val_may(val_run(u.drop_last()), u.last()));
    }
}

/// ... for a path that both have.
proof fn lemma_path_owes(a: SpecConn, b: SpecConn, q: PathId)
    requires
        trs_lawful(a),
        trs_lawful(b),
        a.paths.paths.has(q),
        b.paths.paths.has(q),
        tr_grew(tr(a.paths.paths, q), tr(b.paths.paths, q)),
        forall|i: int| tr(a.paths.paths, q).len() <= i < tr(b.paths.paths, q).len() ==> !((#[trigger] tr(b.paths.paths, q)[i]) is Challenged),
    ensures
        owed_ch(b, q) + echoed_from(tr(b.paths.paths, q), tr(a.paths.paths, q).len() as int) == owed_ch(a, q),
{
    super::conn_vocab::unfold::lemma_unfold_v_has_path(a, q);
    super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
    reveal(trs_lawful);
    a.paths.paths.lemma_wf();
    b.paths.paths.lemma_wf();
    reveal(path_ran);
    let (x, y) = (a.paths.paths.path(q), b.paths.paths.path(q));
    assert(crate::path::path_ok(x) && crate::path::path_ok(y));
    lemma_run_owes(tr(a.paths.paths, q), tr(b.paths.paths, q));
}

/// A challenge that waits after the events `u` waited after `t`, or went out since; none was drawn since.
proof fn lemma_run_out(t: Seq<AmpEv>, u: Seq<AmpEv>, d: [u8; 8]) -> (i: int)
    requires
        tr_grew(t, u),
        !val_run(u).owed && (val_run(u).challenge matches Some(c) && c.0 == d),
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Started),
    ensures
        i < 0 ==> !val_run(t).owed && (val_run(t).challenge matches Some(c) && c.0 == d),
        i >= 0 ==> t.len() <= i < u.len() && (u[i] matches AmpEv::Asked { data, .. } && data == d),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
        -1
    } else if u.last() is Asked {
        u.len() - 1
    } else {
        assert(!(u[u.len() - 1] is Started));
        let v = u.drop_last();
        let i = lemma_run_out(t, v, d);
        assert(i >= 0 ==> v[i] == u[i]);
        i
    }
}

/// ... for a path that both have.
proof fn lemma_path_out(a: SpecConn, b: SpecConn, q: PathId, d: [u8; 8]) -> (i: int)
    requires
        trs_lawful(a),
        trs_lawful(b),
        a.paths.paths.has(q),
        asked_out(b, q, d),
        tr_grew(tr(a.paths.paths, q), tr(b.paths.paths, q)),
        forall|i: int| tr(a.paths.paths, q).len() <= i < tr(b.paths.paths, q).len() ==> !((#[trigger] tr(b.paths.paths, q)[i]) is Started),
    ensures
        i < 0 ==> asked_out(a, q, d),
        i >= 0 ==> tr(a.paths.paths, q).len() <= i < tr(b.paths.paths, q).len() && (tr(b.paths.paths, q)[i] matches AmpEv::Asked { data, .. } && data == d),
{
    reveal(trs_lawful);
    a.paths.paths.lemma_wf();
    b.paths.paths.lemma_wf();
    reveal(path_ran);
    let (x, y) = (a.paths.paths.path(q), b.paths.paths.path(q));
    assert(crate::path::path_ok(x) && crate::path::path_ok(y));
    lemma_run_out(tr(a.paths.paths, q), tr(b.paths.paths, q), d)
}

proof fn lemma_asks_timed(a: SpecConn, b: SpecConn)
    requires
        trs_lawful(a),
        trs_lawful(b),
        super::conn_paths::conn_paths_timed(a, b),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
    ensures
        asks_out(a, b, None),
{
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(b, q, d) implies asked_out(a, q, d) by {
        reveal(paths_step);
        let w = PathWhy::Timer(a.v_pto_spec());
        assert(tr_grew(tr(x, q), tr(y, q)));
        assert forall|i: int| tr(x, q).len() <= i < tr(y, q).len() implies !((#[trigger] tr(y, q)[i]) is Started) && !(tr(y, q)[i] is Asked) by {
            assert(why_ok(w, tr(y, q)[i], b.now, Seq::empty()));
        }
        let i = lemma_path_out(a, b, q, d);
    }
    reveal(asks_out);
}

#[verifier::spinoff_prover]
proof fn lemma_asks_sent(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>, now: u64)
    requires
        trs_lawful(a),
        trs_lawful(b),
        paths_sent(a.paths.paths, b.paths.paths, r, now),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
    ensures
        asks_out(a, b, r),
{
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(b, q, d) implies asked_out(a, q, d) || (r matches Some(z) && z.path == q && path_frames(z).contains(
        SpecFrame::PathChallenge(d@))) by {
        reveal(paths_sent);
        reveal(tr_same);
        let (t, u) = (tr(x, q), tr(y, q));
        if r is Some && (r->0).path == q {
            let z = r->0;
            let (fs, n) = (path_frames(z), out_datagram_len(z));
            assert forall|i: int| t.len() <= i < u.len() implies !((#[trigger] u[i]) is Started) && (u[i] matches AmpEv::Asked { data, .. } ==> fs[i
                - t.len()] == SpecFrame::PathChallenge(data@) && i - t.len() < fs.len()) by {
                if i < u.len() - 1 {
                    let j = i - t.len();
                    assert(frame_out(u[t.len() + j], fs[j], now, n));
                }
            }
            let i = lemma_path_out(a, b, q, d);
            assert(i >= 0 ==> fs[i - t.len()] == SpecFrame::PathChallenge(d@));
        } else {
            assert(t == u);
            let i = lemma_path_out(a, b, q, d);
        }
    }
    reveal(asks_out);
}

/// The timer answers nothing and owes nothing.
pub proof fn lemma_echoes_timed(a: SpecConn, b: SpecConn)
    requires
        trs_lawful(a),
        trs_lawful(b),
        super::conn_paths::conn_paths_timed(a, b),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
    ensures
        echoes_out(a, b, None),
{
    reveal(echoes_out);
    lemma_asks_timed(a, b);
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(None, q) <= owed_ch(a, q) by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
        if y.has(q) {
            reveal(paths_step);
            let w = PathWhy::Timer(a.v_pto_spec());
            assert(tr_grew(tr(x, q), tr(y, q)));
            assert forall|i: int| tr(x, q).len() <= i < tr(y, q).len() implies !((#[trigger] tr(y, q)[i]) is Challenged) by {
                assert(why_ok(w, tr(y, q)[i], b.now, Seq::empty()));
            }
            lemma_path_owes(a, b, q);
            lemma_echoed_pos(tr(y, q), tr(x, q).len() as int);
        }
    }
}

proof fn lemma_echoed_pos(t: Seq<AmpEv>, n: int)
    ensures
        echoed_from(t, n) >= 0,
    decreases t.len(),
{
    if !(t.len() <= n || t.len() == 0) {
        lemma_echoed_pos(t.drop_last(), n);
    }
}

proof fn lemma_echoed_frames(u: Seq<AmpEv>, n: int, fs: Seq<SpecFrame>, now: u64, len: nat)
    requires
        0 <= n,
        u.len() == n + fs.len(),
        forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] u[n + i], fs[i], now, len),
    ensures
        echoed_from(u, n) == resp_n(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let (v, gs) = (u.drop_last(), fs.drop_last());
        assert forall|i: int| 0 <= i < gs.len() implies frame_out(#[trigger] v[n + i], gs[i], now, len) by {
            assert(v[n + i] == u[n + i]);
        }
        lemma_echoed_frames(v, n, gs, now, len);
        assert(frame_out(u[n + (fs.len() - 1)], fs[fs.len() - 1], now, len));
    }
}

/// A poll takes off what it answers.
#[verifier::spinoff_prover]
pub proof fn lemma_echoes_sent(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>, now: u64)
    requires
        trs_lawful(a),
        trs_lawful(b),
        paths_sent(a.paths.paths, b.paths.paths, r, now),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
        r matches Some(d) ==> a.paths.paths.has(d.path),
    ensures
        echoes_out(a, b, r),
{
    reveal(echoes_out);
    lemma_asks_sent(a, b, r, now);
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(r, q) <= owed_ch(a, q) by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
        if y.has(q) {
            reveal(paths_sent);
            reveal(tr_same);
            let (t, u) = (tr(x, q), tr(y, q));
            if r is Some && (r->0).path == q {
                let d = r->0;
                let (fs, n) = (path_frames(d), out_datagram_len(d));
                assert forall|i: int| t.len() <= i < u.len() implies !((#[trigger] u[i]) is Challenged) by {
                    if i < u.len() - 1 {
                        let j = i - t.len();
                        assert(frame_out(u[t.len() + j], fs[j], now, n));
                    }
                }
                lemma_path_owes(a, b, q);
                let v = u.drop_last();
                assert forall|i: int| 0 <= i < fs.len() implies frame_out(#[trigger] v[t.len() + i], fs[i], now, n) by {
                    assert(v[t.len() + i] == u[t.len() + i]);
                }
                lemma_echoed_frames(v, t.len() as int, fs, now, n);
            } else {
                assert(t == u);
                lemma_path_owes(a, b, q);
                lemma_echoed_pos(u, t.len() as int);
            }
        }
    }
}

// ---- What they refuse.

/// More owed than was and came; and an answer sent that stays owed.
pub proof fn lemma_echoes_rejects(a: SpecConn, b: SpecConn, q: PathId, r: Option<SpecOutDatagram>)
    requires
        b.v_phase_spec() is Open,
        b.rx_log == a.rx_log,
        owed_ch(b, q) > owed_ch(a, q) || resp_on(r, q) > 0 && owed_ch(b, q) == owed_ch(a, q),
    ensures
        owed_ch(b, q) > owed_ch(a, q) ==> !echoes_fed(a, b),
        resp_on(r, q) > 0 ==> !echoes_out(a, b, r),
{
    reveal(echoes_fed);
    reveal(echoes_out);
}

/// A challenge that still waits though its answer came; and one that waits and never went.
pub proof fn lemma_answered_waits_rejects(a: SpecConn, b: SpecConn, q: PathId, d: [u8; 8], k: int, r: Option<SpecOutDatagram>)
    requires
        b.v_phase_spec() is Open,
        asked_out(b, q, d),
    ensures
        a.rx_log.len() <= k < b.rx_log.len() && answers(b.rx_log[k], d@) && !asked_too(a, q, d) ==> !echoes_fed(a, b),
        !asked_out(a, q, d) && r is None ==> !echoes_out(a, b, r),
{
    reveal(echoes_fed);
    reveal(echoes_out);
    reveal(asks_fed);
    reveal(asks_out);
}

/// The PATH_CHALLENGE frames of all packets of `l`.
pub open spec fn ch_all(l: Seq<RxPkt>) -> int
    decreases l.len(),
{
    if l.len() == 0 {
        0
    } else {
        ch_all(l.drop_last()) + v_count_ch(l.last().p.frames)
    }
}

} // verus!

//! RFC 9000 §8.2.2: how many PATH_CHALLENGEs a path has still to answer. `echoes_fed`: a call that sends nothing leaves it no more
//! than there were and came in the packets it processed on that path. `echoes_out`: a call that sends takes off each one it answers.
//! They compose, so the layers above can say of a run's own frames why a packet's challenges found no room (`refusals::dropped_for`).
//! The same calls and the challenges of our own (§8.2.3): one that is out was sent, and nothing answered it since (`asks_fed`, `asks_out`).
//! And each challenge's data, not their number alone: a packet processed queues every one it holds (`holds_fed`), and one leaves the
//! queue only in a PATH_RESPONSE with its data, sent on its path (`holds_out`).
use vstd::prelude::*;

use super::conn_fed::{answers, trs_lawful};
use super::conn_paths::conn_paths_kept;
use super::conn_view::{RxPkt, SpecConn};
use super::conn_vocab::v_count_ch;
use super::path_heard::{frame_out, path_frames, paths_sent, paths_step, tr, tr_grew, tr_same, why_ok, PathWhy};
use super::path_run::{path_ran, run_may, val_may, val_run, val_step};
use crate::amp::AmpEv;
use crate::conn::{conn_counted, conn_marked, gate_moves, marks_from, marks_run, out_unanswered, challenges_in, data_views, known_path, owed_cap,
    owed_ch, packet_runs, packet_taken, path_took, paths_took, taken_frames};
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecPlain};
use crate::frame::SpecFrame;
use crate::path::{SpecPath, MAX_RESPONSES};
use crate::rfc_conn::{conn_took_logged, marked_pkts, rx_time};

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

/// Path `q` has the PATH_CHALLENGE with the data `y` still to echo.
pub open spec fn to_echo(c: SpecConn, q: PathId, y: Seq<u8>) -> bool {
    c.paths.paths.has(q) && data_views(c.paths.paths.path(q).responses).contains(y)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
//# On receiving a PATH_CHALLENGE frame, an endpoint MUST respond by
//# echoing the data contained in the PATH_CHALLENGE frame in a
//# PATH_RESPONSE frame.
/// From `a` to `b` nothing was sent: what waited for its echo still does, and so does every challenge of a packet logged since. (A path
/// of a table that was never built by the connection could hold more than `MAX_RESPONSES`: nothing is said of one.)
#[verifier::opaque]
pub open spec fn holds_fed(a: SpecConn, b: SpecConn) -> bool {
    &&& forall|q: PathId| #[trigger] owed_ch(a, q) <= MAX_RESPONSES ==> owed_ch(b, q) <= MAX_RESPONSES
    &&& forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(a, q, y) && owed_ch(a, q) <= MAX_RESPONSES ==> to_echo(b, q, y)
    &&& forall|k: int, y: Seq<u8>|
        a.rx_log.len() <= k < b.rx_log.len() && #[trigger] b.rx_log[k].p.frames.contains(SpecFrame::PathChallenge(y)) && owed_ch(a, b.rx_log[k].path)
            <= MAX_RESPONSES ==> to_echo(b, b.rx_log[k].path, y)
}

/// From `a` to `b` nothing came, and `r` was sent: what waited for its echo still does, or `r` carries it.
#[verifier::opaque]
pub open spec fn holds_out(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(a, q, y) ==> to_echo(b, q, y) || (r matches Some(x) && x.path == q && path_frames(x).contains(
        SpecFrame::PathResponse(y)))
}

/// From `a` to `b` nothing was sent, and a connection open after was open before: no path owes more than it did and came on it since.
#[verifier::opaque]
pub open spec fn echoes_fed(a: SpecConn, b: SpecConn) -> bool {
    b.v_phase_spec() is Open ==> {
        &&& a.v_phase_spec() is Open
        &&& forall|q: PathId| #[trigger] owed_ch(b, q) <= owed_ch(a, q) + log_ch(b.rx_log, q) - log_ch(a.rx_log, q)
        &&& asks_fed(a, b)
        &&& holds_fed(a, b)
    }
}

/// From `a` to `b` nothing came, and `r` was sent: its answers are taken off.
#[verifier::opaque]
pub open spec fn echoes_out(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    &&& forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(r, q) <= owed_ch(a, q)
    &&& asks_out(a, b, r)
    &&& holds_out(a, b, r)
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
    reveal(holds_fed);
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
        assert(a.rx_log.is_prefix_of(b.rx_log) && b.rx_log.is_prefix_of(c.rx_log)) by {
            reveal(asks_fed);
        }
        lemma_holds_trans(a, b, c);
    }
}

proof fn lemma_holds_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        holds_fed(a, b),
        holds_fed(b, c),
        a.rx_log.is_prefix_of(b.rx_log),
        b.rx_log.is_prefix_of(c.rx_log),
    ensures
        holds_fed(a, c),
{
    reveal(holds_fed);
    assert forall|q: PathId| #[trigger] owed_ch(a, q) <= MAX_RESPONSES implies owed_ch(c, q) <= MAX_RESPONSES by {
        assert(owed_ch(b, q) <= MAX_RESPONSES);
    }
    assert forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(a, q, y) && owed_ch(a, q) <= MAX_RESPONSES implies to_echo(c, q, y) by {
        assert(to_echo(b, q, y) && owed_ch(b, q) <= MAX_RESPONSES);
    }
    assert forall|k: int, y: Seq<u8>| a.rx_log.len() <= k < c.rx_log.len() && #[trigger] c.rx_log[k].p.frames.contains(SpecFrame::PathChallenge(y))
        && owed_ch(a, c.rx_log[k].path) <= MAX_RESPONSES implies to_echo(c, c.rx_log[k].path, y) by {
        let q = c.rx_log[k].path;
        assert(owed_ch(b, q) <= MAX_RESPONSES);
        if k < b.rx_log.len() {
            assert(b.rx_log[k] == c.rx_log[k]);
            assert(b.rx_log[k].p.frames.contains(SpecFrame::PathChallenge(y)));
            assert(to_echo(b, b.rx_log[k].path, y));
        }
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
    reveal(holds_fed);
    reveal(holds_out);
    assert forall|q: PathId| #[trigger] owed_ch(a, q) <= MAX_RESPONSES implies owed_ch(b, q) <= MAX_RESPONSES by {
        assert(owed_ch(b, q) <= owed_ch(a, q));
    }
}

/// Paths that owe what they owed, and no answer sent.
pub proof fn lemma_echoes_still(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>)
    requires
        forall|q: PathId| #[trigger] a.paths.paths.has(q) ==> b.paths.paths.has(q),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) ==> a.paths.paths.has(q) && b.paths.paths.path(q).responses == a.paths.paths.path(q).responses
            && b.paths.paths.path(q).challenge == a.paths.paths.path(q).challenge && b.paths.paths.path(q).owed == a.paths.paths.path(q).owed,
        r matches Some(d) ==> path_frames(d).len() == 0,
    ensures
        echoes_out(a, b, r),
{
    reveal(echoes_out);
    reveal(asks_out);
    reveal(holds_out);
    assert forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(a, q, y) implies to_echo(b, q, y) by {
        assert(b.paths.paths.has(q));
    }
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

/// A frame of a packet logged is one of the frames taken.
proof fn lemma_taken_frame(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, k: int, f: SpecFrame)
    requires
        took.len() <= ps.len(),
        0 <= k < marked_pkts(path, now, sent, ps, took).len(),
        marked_pkts(path, now, sent, ps, took)[k].p.frames.contains(f),
    ensures
        marked_pkts(path, now, sent, ps, took)[k].path == path,
        taken_frames(ps, took).contains(f),
    decreases took.len(),
{
    if took.len() > 0 {
        let (n, t) = (took.len() - 1, took.drop_last());
        let a = marked_pkts(path, now, sent, ps, t);
        let g = taken_frames(ps, t);
        if k < a.len() {
            assert(marked_pkts(path, now, sent, ps, took)[k] == a[k]);
            lemma_taken_frame(path, now, sent, ps, t, k, f);
            let i = g.index_of(f);
            assert(taken_frames(ps, took)[i] == f);
        } else {
            let i = ps[n].frames.index_of(f);
            assert(taken_frames(ps, took)[g.len() + i] == f);
        }
    }
}

/// The data of a PATH_CHALLENGE among `fs` is among their challenges'.
proof fn lemma_ch_has(fs: Seq<SpecFrame>, y: Seq<u8>)
    requires
        fs.contains(SpecFrame::PathChallenge(y)),
    ensures
        challenges_in(fs).contains(y),
    decreases fs.len(),
{
    let f = SpecFrame::PathChallenge(y);
    let i = fs.index_of(f);
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == f);
        lemma_ch_has(fs.drop_last(), y);
        let c = challenges_in(fs.drop_last());
        let j = c.index_of(y);
        assert(challenges_in(fs)[j] == y);
    } else {
        assert(fs.last() == f);
        assert(challenges_in(fs)[challenges_in(fs).len() - 1] == y);
    }
}

// ---- The gate drops a packet with more challenges than there is room for, whole.

/// So the walk over a datagram's packets queued every challenge of those processed.
proof fn lemma_walk_owed(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
        owed_ch(v, path) <= MAX_RESPONSES,
    ensures
        took.len() == ps.len(),
        owed_ch(v2, path) == owed_ch(v, path) + challenges_in(taken_frames(ps, took)).len(),
        owed_ch(v2, path) <= MAX_RESPONSES,
    decreases ps.len(),
{
    reveal(marks_run);
    if ps.len() == 0 {
        assert(taken_frames(ps, took) =~= Seq::<SpecFrame>::empty());
        assert(challenges_in(taken_frames(ps, took)) =~= Seq::<Seq<u8>>::empty());
    } else {
        let (n, p) = (ps.len() - 1, ps.last());
        let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, p, v2)
            && took.last() == packet_taken(m, path, len, first, p);
        lemma_walk_owed(v, path, len, first, ps.drop_last(), took.drop_last(), m);
        lemma_taken_same(ps, took.drop_last());
        let g = taken_frames(ps, took.drop_last());
        if took.last() {
            assert(taken_frames(ps, took) == g + p.frames);
            lemma_ch_app(g, p.frames);
            lemma_ch_count(p.frames);
            reveal(packet_runs);
            reveal(gate_moves);
            super::conn_vocab::unfold::lemma_unfold_v_gate_spec(m, path, len, p);
            super::conn_vocab::unfold::lemma_unfold_v_has_path(m, path);
            super::conn_vocab::unfold::lemma_unfold_v_has_path(v2, path);
        } else {
            reveal(packet_runs);
        }
    }
}

/// The frames of the first packets alone are those of the whole datagram's marked among them.
proof fn lemma_taken_same(ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        ps.len() > 0,
        took.len() < ps.len(),
    ensures
        taken_frames(ps.drop_last(), took) == taken_frames(ps, took),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_taken_same(ps, took.drop_last());
        assert(ps.drop_last()[took.len() - 1] == ps[took.len() - 1]);
    }
}

/// What a datagram adds to the queue of its path fits there.
proof fn lemma_dgram_fits(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        a.v_phase_spec() is Open,
        b.v_phase_spec() is Open,
        conn_marked(a, b, path, len, ps, err, took),
        owed_ch(a, path) <= MAX_RESPONSES,
    ensures
        owed_ch(a, path) + challenges_in(taken_frames(ps, took)).len() <= MAX_RESPONSES,
{
    reveal(conn_marked);
    if ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(a, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, b, err, took);
        lemma_walk_owed(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
        lemma_taken_prefix(ps, took, n);
    } else {
        assert(took =~= Seq::<bool>::empty());
        assert(challenges_in(taken_frames(ps, took)) =~= Seq::<Seq<u8>>::empty());
    }
}

/// Unmarked packets add no frame.
proof fn lemma_taken_prefix(ps: Seq<SpecPlain>, took: Seq<bool>, n: int)
    requires
        0 <= n <= ps.len(),
        took.len() == ps.len(),
        forall|i: int| n <= i < took.len() ==> !#[trigger] took[i],
    ensures
        taken_frames(ps.take(n), took.take(n)) == taken_frames(ps, took),
    decreases took.len(),
{
    if n == ps.len() {
        assert(ps.take(n) =~= ps && took.take(n) =~= took);
    } else {
        let (q, t) = (ps.drop_last(), took.drop_last());
        assert(!took[took.len() - 1]);
        assert forall|i: int| n <= i < t.len() implies !#[trigger] t[i] by {
            assert(t[i] == took[i]);
        }
        lemma_taken_prefix(q, t, n);
        lemma_taken_same(ps, t);
        assert(q.take(n) =~= ps.take(n) && t.take(n) =~= took.take(n));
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
        let m = marked_pkts(path, now, sent, ps, took);
        assert(b.rx_log[k] == m[k - a.rx_log.len()]);
        lemma_taken_frame(path, now, sent, ps, took, k - a.rx_log.len(), SpecFrame::PathResponse(d@));
        reveal(paths_took);
        reveal(out_unanswered);
        assert(y.has(q) && crate::path::answers(y.path(q), d));
        let r = choose|r: PathId| r != q && #[trigger] x.has(r) && crate::path::answers(x.path(r), d);
        assert(asked_out(a, r, d));
    }
    reveal(asks_fed);
}

pub proof fn lemma_echoes_took(a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        took.len() == ps.len(),
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && b.v_dgram_took(a, path, ps, took),
        conn_took_logged(a, b, path, len, now, ps, err, took),
        forall|q: PathId| #[trigger] a.paths.paths.has(q) ==> b.paths.paths.has(q),
    ensures
        echoes_fed(a, b),
{
    reveal(echoes_fed);
    let (t, sent) = (rx_time(a, now), a.out_log.len());
    assert(b.rx_log == a.rx_log + marked_pkts(path, t, sent, ps, took) && conn_marked(a, b, path, len, ps, err, took)) by {
        reveal(conn_took_logged);
    }
    if b.v_phase_spec() is Open {
        super::conn_vocab::unfold::lemma_unfold_v_dgram_took(b, a, path, ps, took);
        lemma_asks_took(a, b, path, t, sent, ps, took);
        lemma_owed_took(a, b, path, t, sent, ps, took);
        lemma_holds_took(a, b, path, len, t, sent, ps, err, took);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_owed_took(a: SpecConn, b: SpecConn, path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() == ps.len(),
        paths_took(a.paths.paths, b.paths.paths, a.hs.hs_path, path, taken_frames(ps, took)),
        b.rx_log == a.rx_log + marked_pkts(path, now, sent, ps, took),
    ensures
        forall|q: PathId| #[trigger] owed_ch(b, q) <= owed_ch(a, q) + log_ch(b.rx_log, q) - log_ch(a.rx_log, q),
{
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

#[verifier::spinoff_prover]
proof fn lemma_holds_took(a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, sent: nat, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    took: Seq<bool>)
    requires
        took.len() == ps.len(),
        a.v_phase_spec() is Open,
        b.v_phase_spec() is Open,
        conn_marked(a, b, path, len, ps, err, took),
        paths_took(a.paths.paths, b.paths.paths, a.hs.hs_path, path, taken_frames(ps, took)),
        b.rx_log == a.rx_log + marked_pkts(path, now, sent, ps, took),
        forall|q: PathId| #[trigger] a.paths.paths.has(q) ==> b.paths.paths.has(q),
    ensures
        holds_fed(a, b),
{
    reveal(paths_took);
    reveal(holds_fed);
    let (x, y, fs) = (a.paths.paths, b.paths.paths, taken_frames(ps, took));
    // Path by path: the queue after is the queue before and the challenges taken on it.
    assert forall|q: PathId| #[trigger] y.has(q) && owed_ch(a, q) <= MAX_RESPONSES implies data_views(y.path(q).responses) == data_views(known_path(x, q).responses)
        + (if q == path { challenges_in(fs) } else { Seq::empty() }) && owed_ch(b, q) <= MAX_RESPONSES by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(a, q);
        super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
        let ch = if q == path { challenges_in(fs) } else { Seq::empty() };
        let (p, r) = (known_path(x, q), y.path(q));
        assert(path_took(p, r, ch, fs, q == a.hs.hs_path));
        if q == path {
            lemma_dgram_fits(a, b, path, len, ps, err, took);
        }
        assert(data_views(p.responses).len() == p.responses.len());
        assert(data_views(r.responses).len() == r.responses.len());
        assert((data_views(p.responses) + ch).len() <= MAX_RESPONSES);
        assert(data_views(r.responses) =~= data_views(p.responses) + ch);
    }
    assert forall|q: PathId| #[trigger] owed_ch(a, q) <= MAX_RESPONSES implies owed_ch(b, q) <= MAX_RESPONSES by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(b, q);
        if y.has(q) {
        }
    }
    assert forall|q: PathId, d: Seq<u8>| #[trigger] to_echo(a, q, d) && owed_ch(a, q) <= MAX_RESPONSES implies to_echo(b, q, d) by {
        assert(y.has(q));
        let v = data_views(x.path(q).responses);
        let i = v.index_of(d);
        assert(data_views(y.path(q).responses)[i] == d);
    }
    assert forall|k: int, d: Seq<u8>| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] b.rx_log[k].p.frames.contains(SpecFrame::PathChallenge(d))
        && owed_ch(a, b.rx_log[k].path) <= MAX_RESPONSES implies to_echo(b, b.rx_log[k].path, d) by {
        let m = marked_pkts(path, now, sent, ps, took);
        let j = k - a.rx_log.len();
        assert(b.rx_log[k] == m[j]);
        lemma_taken_frame(path, now, sent, ps, took, j, SpecFrame::PathChallenge(d));
        lemma_ch_has(fs, d);
        assert(y.has(path)) by {
            assert(fs.len() > 0);
        }
        let (v, c) = (data_views(known_path(x, path).responses), challenges_in(fs));
        let i = c.index_of(d);
        assert(data_views(y.path(path).responses)[v.len() + i] == d);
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
    lemma_holds_timed(a, b);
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

/// A challenge queued after the events `t` is queued after `u`, or was echoed in between.
proof fn lemma_run_holds(t: Seq<AmpEv>, u: Seq<AmpEv>, d: [u8; 8]) -> (i: int)
    requires
        tr_grew(t, u),
        run_may(u),
        val_run(t).responses.contains(d),
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Challenged),
    ensures
        i < 0 ==> val_run(u).responses.contains(d),
        i >= 0 ==> t.len() <= i < u.len() && u[i] == AmpEv::Echoed(d),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
        -1
    } else {
        let v = u.drop_last();
        let j = lemma_run_holds(t, v, d);
        assert(u.last() == u[u.len() - 1]);
        assert(val_may(val_run(v), u.last()));
        if j >= 0 {
            assert(v[j] == u[j]);
            j
        } else if u.last() is Echoed {
            let s = val_run(v).responses;
            let k = s.index_of(d);
            if k == 0 {
                u.len() - 1
            } else {
                assert(s.drop_first()[k - 1] == d);
                -1
            }
        } else {
            -1
        }
    }
}

/// ... for a path that both have.
proof fn lemma_path_holds(a: SpecConn, b: SpecConn, q: PathId, d: [u8; 8]) -> (i: int)
    requires
        trs_lawful(a),
        trs_lawful(b),
        a.paths.paths.has(q),
        b.paths.paths.has(q),
        a.paths.paths.path(q).responses.contains(d),
        tr_grew(tr(a.paths.paths, q), tr(b.paths.paths, q)),
        forall|i: int| tr(a.paths.paths, q).len() <= i < tr(b.paths.paths, q).len() ==> !((#[trigger] tr(b.paths.paths, q)[i]) is Challenged),
    ensures
        i < 0 ==> b.paths.paths.path(q).responses.contains(d),
        i >= 0 ==> tr(a.paths.paths, q).len() <= i < tr(b.paths.paths, q).len() && tr(b.paths.paths, q)[i] == AmpEv::Echoed(d),
{
    reveal(trs_lawful);
    a.paths.paths.lemma_wf();
    b.paths.paths.lemma_wf();
    reveal(path_ran);
    let (x, y) = (a.paths.paths.path(q), b.paths.paths.path(q));
    assert(crate::path::path_ok(x) && crate::path::path_ok(y));
    lemma_run_holds(tr(a.paths.paths, q), tr(b.paths.paths, q), d)
}

/// The data of `d` is queued on `q`: which of its queued values has it.
proof fn lemma_queued(c: SpecConn, q: PathId, y: Seq<u8>) -> (d: [u8; 8])
    requires
        to_echo(c, q, y),
    ensures
        d@ == y,
        c.paths.paths.path(q).responses.contains(d),
{
    let s = c.paths.paths.path(q).responses;
    let i = data_views(s).index_of(y);
    assert(s[i]@ == y);
    s[i]
}

proof fn lemma_queued_data(c: SpecConn, q: PathId, d: [u8; 8])
    requires
        c.paths.paths.has(q),
        c.paths.paths.path(q).responses.contains(d),
    ensures
        to_echo(c, q, d@),
{
    let s = c.paths.paths.path(q).responses;
    let i = s.index_of(d);
    assert(data_views(s)[i] == d@);
}

proof fn lemma_holds_timed(a: SpecConn, b: SpecConn)
    requires
        trs_lawful(a),
        trs_lawful(b),
        super::conn_paths::conn_paths_timed(a, b),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
    ensures
        holds_out(a, b, None),
{
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId, z: Seq<u8>| #[trigger] to_echo(a, q, z) implies to_echo(b, q, z) by {
        assert(y.has(q));
        reveal(paths_step);
        let w = PathWhy::Timer(a.v_pto_spec());
        assert(tr_grew(tr(x, q), tr(y, q)));
        assert forall|i: int| tr(x, q).len() <= i < tr(y, q).len() implies !((#[trigger] tr(y, q)[i]) is Challenged) && !(tr(y, q)[i] is Echoed) by {
            assert(why_ok(w, tr(y, q)[i], b.now, Seq::empty()));
        }
        let d = lemma_queued(a, q, z);
        let i = lemma_path_holds(a, b, q, d);
        lemma_queued_data(b, q, d);
    }
    reveal(holds_out);
}

proof fn lemma_holds_sent(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>, now: u64)
    requires
        trs_lawful(a),
        trs_lawful(b),
        paths_sent(a.paths.paths, b.paths.paths, r, now),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
    ensures
        holds_out(a, b, r),
{
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId, z: Seq<u8>| #[trigger] to_echo(a, q, z) implies to_echo(b, q, z) || (r matches Some(w) && w.path == q && path_frames(w).contains(
        SpecFrame::PathResponse(z))) by {
        assert(y.has(q));
        reveal(paths_sent);
        reveal(tr_same);
        let (t, u) = (tr(x, q), tr(y, q));
        let d = lemma_queued(a, q, z);
        if r is Some && (r->0).path == q {
            let w = r->0;
            let (fs, n) = (path_frames(w), out_datagram_len(w));
            assert forall|i: int| t.len() <= i < u.len() implies !((#[trigger] u[i]) is Challenged) && (u[i] == AmpEv::Echoed(d) ==> fs[i - t.len()]
                == SpecFrame::PathResponse(z) && i - t.len() < fs.len()) by {
                if i < u.len() - 1 {
                    let j = i - t.len();
                    assert(frame_out(u[t.len() + j], fs[j], now, n));
                }
            }
            let i = lemma_path_holds(a, b, q, d);
            if i >= 0 {
                assert(fs[i - t.len()] == SpecFrame::PathResponse(z));
            } else {
                lemma_queued_data(b, q, d);
            }
        } else {
            assert(t == u);
            let i = lemma_path_holds(a, b, q, d);
            lemma_queued_data(b, q, d);
        }
    }
    reveal(holds_out);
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
    lemma_holds_sent(a, b, r, now);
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

/// `a` with the marks of a poll (`conn_paths::conn_smalls`) owes, asks and holds what `a` does.
pub proof fn lemma_echoes_marked(a: SpecConn, m: crate::path::Paths, now: u64)
    requires
        super::conn_paths::conn_smalls(a, m, now),
    ensures
        ({
            let c = SpecConn { paths: super::conn_view::SpecPaths { paths: m, ..a.paths }, ..a };
            &&& forall|q: PathId| #[trigger] m.has(q) == a.paths.paths.has(q)
            &&& forall|q: PathId| #[trigger] owed_ch(c, q) == owed_ch(a, q)
            &&& forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(c, q, d) == asked_out(a, q, d)
            &&& forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(c, q, y) == to_echo(a, q, y)
            &&& c.v_phase_spec() == a.v_phase_spec()
        }),
{
    reveal(crate::path::paths_marked);
    let c = SpecConn { paths: super::conn_view::SpecPaths { paths: m, ..a.paths }, ..a };
    super::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
    super::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    assert forall|q: PathId| #[trigger] owed_ch(c, q) == owed_ch(a, q) by {
        super::conn_vocab::unfold::lemma_unfold_v_has_path(a, q);
        super::conn_vocab::unfold::lemma_unfold_v_has_path(c, q);
        assert(m.path(q).responses == a.paths.paths.path(q).responses);
    }
}

/// `lemma_echoes_sent` from before the marks.
pub proof fn lemma_echoes_polled(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>)
    requires
        trs_lawful(a),
        trs_lawful(b),
        super::conn_paths::conn_paths_polled(a, b, r),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
        r matches Some(d) ==> a.paths.paths.has(d.path),
    ensures
        echoes_out(a, b, r),
{
    let m = choose|m: crate::path::Paths| #[trigger] super::conn_paths::conn_smalls(a, m, b.now) && paths_sent(m, b.paths.paths, r, b.now);
    let c = SpecConn { paths: super::conn_view::SpecPaths { paths: m, ..a.paths }, ..a };
    lemma_echoes_marked(a, m, b.now);
    super::conn_fed::lemma_lawful_marked(a, m, b.now);
    lemma_echoes_sent(c, b, r, b.now);
    lemma_out_marked(a, c, b, r);
}

/// Nothing came, and what is owed, asked and held is the same.
pub proof fn lemma_fed_same(a: SpecConn, b: SpecConn)
    requires
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        b.rx_log == a.rx_log,
        forall|q: PathId| #[trigger] owed_ch(b, q) == owed_ch(a, q),
        forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(b, q, d) == asked_out(a, q, d),
        forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(b, q, y) == to_echo(a, q, y),
    ensures
        echoes_fed(a, b),
{
    reveal(echoes_fed);
    reveal(asks_fed);
    reveal(holds_fed);
    assert forall|q: PathId| #[trigger] owed_ch(a, q) <= MAX_RESPONSES implies owed_ch(b, q) <= MAX_RESPONSES by {
        assert(owed_ch(b, q) == owed_ch(a, q));
    }
    assert forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(a, q, y) implies to_echo(b, q, y) by {
        assert(to_echo(b, q, y) == to_echo(a, q, y));
    }
}

/// `echoes_out` reads no mark.
pub proof fn lemma_out_marked(a: SpecConn, c: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>)
    requires
        forall|q: PathId| #[trigger] owed_ch(c, q) == owed_ch(a, q),
        forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(c, q, d) == asked_out(a, q, d),
        forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(c, q, y) == to_echo(a, q, y),
    ensures
        echoes_out(c, b, r) == echoes_out(a, b, r),
{
    reveal(echoes_out);
    reveal(asks_out);
    reveal(holds_out);
    assert forall|q: PathId, y: Seq<u8>| #[trigger] to_echo(a, q, y) == to_echo(c, q, y) by {}
    assert forall|q: PathId, d: [u8; 8]| #[trigger] asked_out(a, q, d) == asked_out(c, q, d) by {}
    if echoes_out(c, b, r) {
        assert forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(r, q) <= owed_ch(a, q) by {
            assert(owed_ch(c, q) == owed_ch(a, q));
        }
    }
    if echoes_out(a, b, r) {
        assert forall|q: PathId| #[trigger] owed_ch(b, q) + resp_on(r, q) <= owed_ch(c, q) by {
            assert(owed_ch(c, q) == owed_ch(a, q));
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

/// A challenge gone from the queue with nothing received, and with no PATH_RESPONSE that carries it sent: refused both ways.
pub proof fn lemma_dropped_echo_rejects(a: SpecConn, b: SpecConn, q: PathId, y: Seq<u8>, r: Option<SpecOutDatagram>)
    requires
        b.v_phase_spec() is Open,
        owed_ch(a, q) <= MAX_RESPONSES,
        to_echo(a, q, y),
        !to_echo(b, q, y),
    ensures
        !echoes_fed(a, b),
        !(r matches Some(x) && x.path == q && path_frames(x).contains(SpecFrame::PathResponse(y))) ==> !echoes_out(a, b, r),
{
    reveal(echoes_fed);
    reveal(echoes_out);
    reveal(holds_fed);
    reveal(holds_out);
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

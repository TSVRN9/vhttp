//! RFC 9000 §8.1 across a connection's calls. `conn_fed`: a call that does not send adds to what a path received at most the bytes of its
//! own datagram, on that datagram's path, and validates a path only by a packet it logged (`rx_log`). `conn_polled` is one poll's
//! step: the PATH frames and the bytes of its datagram, on its path. `trs_lawful` is what every path's history keeps. They compose,
//! so the layers above can say the anti-amplification limit of a run's own datagrams.
use vstd::prelude::*;

use super::chals_by::{chals_fed, lemma_chals_heard, lemma_chals_still, lemma_chals_trans};
use super::conn_on::of_send;
use super::conn_step::*;
use super::conn_record::*;
use super::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use super::conn_paths::conn_paths_within;
#[cfg(verus_keep_ghost)]
use super::path_by::path_held;
use super::path_heard::{lemma_grew_quiet, path_ev_ok, path_frames, frame_out, paths_heard, paths_sent, paths_step, tr, tr_grew, why_ok};
use super::hs_home::{hs_fed, lemma_hs_still, lemma_hs_took, lemma_hs_trans};
use super::path_run::{lemma_asked, run_may, starts_kept, val_may, val_run};
use super::pipe_step::pipe_mid;
use super::p4d_pipe::pipe_receive_rx;
use super::p4d::SpecKeyPhase;
use super::passes::*;
use super::conn_step::conn_step_pass;
use crate::amp::{amp_ok, recv_sum, sent_sum, validated_in, AmpEv};
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::conn::recv_counted;
use crate::protect::SpecRx;

verus! {

/// `x` is a Handshake packet that came on path `q`.
pub open spec fn hs_on(x: RxPkt, q: PathId) -> bool {
    x.path == q && x.p.kind is Handshake
}

/// `x` has a PATH_RESPONSE with the data `d`.
pub open spec fn answers(x: RxPkt, d: Seq<u8>) -> bool {
    x.p.frames.contains(SpecFrame::PathResponse(d))
}

/// `x` came on path `q` under the ID `d` of ours.
pub open spec fn came_under(x: RxPkt, q: PathId, d: Seq<u8>) -> bool {
    x.path == q && x.p.dcid == d
}

/// If event `e` validates path `q`, a packet of `l` did; if it is an ID used there, a packet of `l` came there under it.
pub open spec fn backed(l: Seq<RxPkt>, q: PathId, e: AmpEv) -> bool {
    match e {
        AmpEv::Validated => exists|k: int| 0 <= k < l.len() && #[trigger] hs_on(l[k], q),
        AmpEv::Answered(x) => exists|k: int| 0 <= k < l.len() && #[trigger] answers(l[k], x@),
        AmpEv::Used(x) => exists|k: int| 0 <= k < l.len() && #[trigger] came_under(l[k], q, x),
        _ => true,
    }
}

/// From `a` to `b` nothing was sent (nor logged as sent); at most `n` bytes were received, on `path`; every packet logged came there; each validation is by a
/// packet logged; no other path is new; no path held is given up, and `path` is held if a packet was logged or it is new (`path_held`).
#[verifier::opaque]
pub open spec fn conn_fed(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat) -> bool {
    &&& (b.rs is Some) == (a.rs is Some)
    &&& b.out_log == a.out_log
    // the connection's clock does not go back
    &&& a.now <= b.now
    &&& a.rx_log.len() <= b.rx_log.len() && b.rx_log.take(a.rx_log.len() as int) == a.rx_log
    &&& forall|k: int| a.rx_log.len() <= k < b.rx_log.len() ==> path == Some((#[trigger] b.rx_log[k]).path)
    &&& forall|i: PathId| #[trigger] b.paths.paths.ever(i) ==> a.paths.paths.ever(i) || path == Some(i)
    &&& forall|i: PathId| #[trigger] a.paths.paths.ever(i) ==> b.paths.paths.ever(i)
    // a path held now was held, or is the datagram's, under an id new to the connection
    &&& forall|i: PathId| #[trigger] b.paths.paths.has(i) ==> a.paths.paths.has(i) || path == Some(i) && !a.paths.paths.ever(i)
    &&& forall|i: PathId| tr_grew(tr(a.paths.paths, i), #[trigger] tr(b.paths.paths, i))
    &&& forall|i: PathId, m: int|
        tr(a.paths.paths, i).len() <= m < tr(b.paths.paths, i).len() ==> !of_send(#[trigger] tr(b.paths.paths, i)[m]) && backed(
            b.rx_log.skip(a.rx_log.len() as int),
            i,
            tr(b.paths.paths, i)[m],
        )
    // RFC 9000 §8.2.4: a validation abandoned is so at a time the connection's clock has reached
    &&& forall|i: PathId, m: int|
        tr(a.paths.paths, i).len() <= m < tr(b.paths.paths, i).len() && (#[trigger] tr(b.paths.paths, i)[m]) is Expired
            ==> tr(b.paths.paths, i)[m]->Expired_now <= b.now
    // and so is one started (§8.2.1)
    &&& forall|i: PathId, m: int|
        tr(a.paths.paths, i).len() <= m < tr(b.paths.paths, i).len() && (#[trigger] tr(b.paths.paths, i)[m]) is Started
            ==> tr(b.paths.paths, i)[m]->Started_now <= b.now
    &&& forall|i: PathId| recv_sum(#[trigger] tr(b.paths.paths, i)) <= recv_sum(tr(a.paths.paths, i)) + if path == Some(i) && (
        a.paths.paths.has(i) || !a.paths.paths.ever(i)) { n } else { 0 }
    // and no less, of a path it holds (RFC 9000 §8.1)
    &&& super::conn_counted::counted_fed(a, b, path, n)
    &&& forall|i: PathId| #[trigger] a.paths.paths.has(i) ==> b.paths.paths.has(i)
    &&& path matches Some(p) ==> path_held(a.paths.paths, b.paths.paths, p, b.rx_log.len() > a.rx_log.len())
    // RFC 9000 §8.2.2: the challenges that arrived are of the packets logged, each once
    &&& chals_fed(a, b)
    // nothing reopens, and no path of an open connection owes more answers than it did and came in those packets (§8.2.2)
    &&& super::echoes::echoes_fed(a, b)
    // a path new to a connection still open is there for a packet processed (§9; docs/rca/2026-12-24-slot-before-open.md)
    &&& b.v_phase_spec() is Open ==> forall|i: PathId| #[trigger] b.paths.paths.has(i) && !a.paths.paths.has(i) ==> b.rx_log.len() > a.rx_log.len()
    // and one that was over, or closing, takes none
    &&& !(a.v_phase_spec() is Open) ==> forall|i: PathId| #[trigger] b.paths.paths.has(i) ==> a.paths.paths.has(i)
    // a closing connection owes its close again only to bytes that came on a path it has (RFC 9000 §10.2.1)
    &&& n == 0 || !(path matches Some(p) && b.paths.paths.has(p)) ==> crate::conn::conn_owed_kept(a, b)
    // a Handshake packet came on the handshake's path, which stays (RFC 9000 §8.1, §9)
    &&& hs_fed(a, b)
    // no challenge was sent: no path has sent data that it had not
    &&& super::path_heard::claims_kept(a.paths.paths, b.paths.paths)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# The endpoint MUST use unpredictable data in every PATH_CHALLENGE frame
    //# so that it can associate the peer's response with the corresponding
    //# PATH_CHALLENGE.
    // an answer was taken only for data that no other path had sent
    &&& super::path_heard::answers_alone(a.paths.paths, b.paths.paths)
    // RFC 9000 §8.2.3: what the PATH_RESPONSEs logged did to the challenges, of a connection still open
    &&& b.v_phase_spec() is Open ==> takes_fed(a, b)
}

/// A packet logged after `a`'s has a PATH_RESPONSE with the data `d`.
pub open spec fn got_resp(a: SpecConn, b: SpecConn, d: [u8; 8]) -> bool {
    exists|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@)
}

/// Each path is as `chal_same` has it (no new challenge is taken for, and none validated is so no more), and a PATH_RESPONSE
/// logged whose data a path still answers for validated that path, where it was the data's sole taker (`path::sole_taker`). The handshake's path
/// stays, and every Handshake packet logged came on it (RFC 9000 §8.1).
#[verifier::opaque]
pub open spec fn takes_fed(a: SpecConn, b: SpecConn) -> bool {
    &&& b.hs.hs_path == a.hs.hs_path
    &&& forall|k: int| a.rx_log.len() <= k < b.rx_log.len() && (#[trigger] b.rx_log[k]).p.kind is Handshake ==> b.rx_log[k].path == a.hs.hs_path
    &&& forall|q: PathId| #[trigger] b.paths.paths.has(q) ==> crate::conn::chal_same(crate::conn::known_path(a.paths.paths, q), b.paths.paths.path(q))
    &&& forall|q: PathId, d: [u8; 8]| b.paths.paths.has(q) && #[trigger] crate::path::takes(b.paths.paths.path(q), d) && got_resp(a, b, d)
        ==> b.paths.paths.state_spec(q) is Validated || !crate::path::sole_taker(a.paths.paths, q, d)
    // and the challenge it answers is out no more, on a validated path too, but where another path had sent the same data
    &&& forall|q: PathId, d: [u8; 8]| b.paths.paths.has(q) && #[trigger] crate::path::answers(b.paths.paths.path(q), d) && got_resp(a, b, d)
        ==> crate::path::sent_elsewhere(a.paths.paths, q, d)
    &&& super::path_heard::sizes_kept(a.paths.paths, b.paths.paths)
    // RFC 9000 §14.2: an answer to a challenge of 1200 bytes that only this path sent showed that it takes them
    &&& forall|q: PathId, d: [u8; 8]| b.paths.paths.has(q) && #[trigger] crate::path::past_wide(crate::conn::known_path(a.paths.paths, q).sent, d)
        && got_resp(a, b, d) && !crate::path::sent_elsewhere(a.paths.paths, q, d) ==> b.paths.paths.path(q).mtu_ok
}

/// What another path had sent among its newest over paths that are as `chal_same` has them, it had sent before.
proof fn lemma_elsewhere_before(a: crate::path::Paths, b: crate::path::Paths, q: PathId, d: [u8; 8])
    requires
        forall|r: PathId| #[trigger] b.has(r) ==> crate::conn::chal_same(crate::conn::known_path(a, r), b.path(r)),
        crate::path::sent_elsewhere(b, q, d),
    ensures
        crate::path::sent_elsewhere(a, q, d),
{
    let r = choose|r: PathId| r != q && #[trigger] b.has(r) && crate::path::recent(b.path(r), d);
    assert(crate::conn::chal_same(crate::conn::known_path(a, r), b.path(r)));
    assert(crate::path::recent(crate::conn::known_path(a, r), d));
    assert(a.has(r));
}

/// A step that logged nothing and left the paths.
proof fn lemma_takes_kept(a: SpecConn, b: SpecConn)
    requires
        b.hs.hs_path == a.hs.hs_path,
        b.rx_log == a.rx_log,
        b.paths.paths == a.paths.paths,
    ensures
        takes_fed(a, b),
{
    reveal(takes_fed);
}

/// A step that logged nothing, whose paths are as `chal_same` has them.
proof fn lemma_takes_quiet(a: SpecConn, b: SpecConn)
    requires
        b.hs.hs_path == a.hs.hs_path,
        b.rx_log == a.rx_log,
        forall|q: PathId| #[trigger] b.paths.paths.has(q) ==> crate::conn::chal_same(crate::conn::known_path(a.paths.paths, q), b.paths.paths.path(q)),
        super::path_heard::sizes_kept(a.paths.paths, b.paths.paths),
    ensures
        takes_fed(a, b),
{
    reveal(takes_fed);
}

/// A send that sent nothing (RFC 9000 §8.2.1): the histories are as they were, and a path's challenges are told by its history.
pub proof fn lemma_takes_unsent(a: SpecConn, b: SpecConn)
    requires
        b.hs.hs_path == a.hs.hs_path,
        b.rx_log == a.rx_log,
        a.paths.paths.wf(),
        b.paths.paths.wf(),
        super::path_heard::tr_same(a.paths.paths, b.paths.paths),
        forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q),
    ensures
        takes_fed(a, b),
{
    reveal(super::path_heard::tr_same);
    let (x, y) = (a.paths.paths, b.paths.paths);
    assert forall|q: PathId| #[trigger] y.has(q) implies crate::conn::chal_same(crate::conn::known_path(x, q), y.path(q)) by {
        x.lemma_wf();
        y.lemma_wf();
        assert(x.has(q));
        assert(x.ever(q) && y.ever(q));
        assert(tr(y, q) == tr(x, q));
        assert(crate::path::path_ok(x.path(q)) && crate::path::path_ok(y.path(q)));
        assert(super::path_run::val_of(x.path(q)) == super::path_run::val_of(y.path(q))) by {
            reveal(super::path_run::path_ran);
        }
        assert forall|d: [u8; 8]| #[trigger] crate::path::recent(y.path(q), d) <==> crate::path::recent(x.path(q), d) by {
            crate::path::lemma_recent_sent(x.path(q), d);
            crate::path::lemma_recent_sent(y.path(q), d);
            assert(x.path(q).amp_trace == y.path(q).amp_trace);
        }
    }
    assert forall|q: PathId| x.has(q) && #[trigger] y.has(q) implies crate::conn::size_kept(x.path(q), y.path(q)) by {
        assert(crate::conn::chal_same(crate::conn::known_path(x, q), y.path(q)));
        x.lemma_wf();
        y.lemma_wf();
        assert(x.ever(q) && y.ever(q));
        assert(tr(y, q) == tr(x, q));
        assert(crate::path::path_ok(x.path(q)) && crate::path::path_ok(y.path(q)));
        assert(super::path_run::val_of(x.path(q)) == super::path_run::val_of(y.path(q))) by {
            reveal(super::path_run::path_ran);
        }
    }
    lemma_takes_quiet(a, b);
}

/// Stretch after stretch: `m` is between.
proof fn lemma_takes_trans(a: SpecConn, m: SpecConn, b: SpecConn)
    requires
        takes_fed(a, m),
        takes_fed(m, b),
        a.rx_log.len() <= m.rx_log.len() <= b.rx_log.len(),
        b.rx_log.take(m.rx_log.len() as int) == m.rx_log,
        forall|q: PathId| #[trigger] a.paths.paths.has(q) ==> m.paths.paths.has(q),
        forall|q: PathId| #[trigger] m.paths.paths.has(q) ==> b.paths.paths.has(q),
    ensures
        takes_fed(a, b),
{
    reveal(takes_fed);
    let (x, y, z) = (a.paths.paths, m.paths.paths, b.paths.paths);
    assert forall|k: int| a.rx_log.len() <= k < b.rx_log.len() && (#[trigger] b.rx_log[k]).p.kind is Handshake implies b.rx_log[k].path == a.hs.hs_path by {
        if k < m.rx_log.len() {
            assert(b.rx_log.take(m.rx_log.len() as int)[k] == b.rx_log[k]);
            assert(m.rx_log[k] == b.rx_log[k]);
        }
    }
    assert forall|q: PathId| #[trigger] z.has(q) implies crate::conn::chal_same(crate::conn::known_path(x, q), z.path(q)) by {
        assert(crate::conn::chal_same(crate::conn::known_path(y, q), z.path(q)));
        if y.has(q) {
            assert(crate::conn::chal_same(crate::conn::known_path(x, q), y.path(q)));
        }
    }
    assert forall|q: PathId, d: [u8; 8]| z.has(q) && #[trigger] crate::path::takes(z.path(q), d) && got_resp(a, b, d)
        implies z.state_spec(q) is Validated || !crate::path::sole_taker(x, q, d) by {
        assert(crate::conn::chal_same(crate::conn::known_path(y, q), z.path(q)));
        assert(crate::path::takes(crate::conn::known_path(y, q), d));
        assert(y.has(q));
        assert(crate::conn::chal_same(crate::conn::known_path(x, q), y.path(q)));
        let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@);
        if crate::path::sole_taker(x, q, d) && !(z.state_spec(q) is Validated) {
            assert(x.has(q));
            if k < m.rx_log.len() {
                assert(b.rx_log.take(m.rx_log.len() as int)[k] == b.rx_log[k]);
                assert(answers(m.rx_log[k], d@));
                assert(got_resp(a, m, d));
                assert(y.state_spec(q) is Validated);
            } else {
                assert(got_resp(m, b, d));
                crate::conn::lemma_sole_stays(x, y, q, d);
            }
        }
    }
    assert forall|q: PathId, d: [u8; 8]| z.has(q) && #[trigger] crate::path::answers(z.path(q), d) && got_resp(a, b, d)
        implies crate::path::sent_elsewhere(x, q, d) by {
        assert(crate::conn::chal_same(crate::conn::known_path(y, q), z.path(q)));
        assert(crate::path::answers(crate::conn::known_path(y, q), d));
        assert(y.has(q));
        let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@);
        if k < m.rx_log.len() {
            assert(b.rx_log.take(m.rx_log.len() as int)[k] == b.rx_log[k]);
            assert(answers(m.rx_log[k], d@));
            assert(got_resp(a, m, d));
        } else {
            assert(got_resp(m, b, d));
            lemma_elsewhere_before(x, y, q, d);
        }
    }
    assert forall|q: PathId, d: [u8; 8]| z.has(q) && #[trigger] crate::path::past_wide(crate::conn::known_path(x, q).sent, d) && got_resp(a, b, d)
        && !crate::path::sent_elsewhere(x, q, d) implies z.path(q).mtu_ok by {
        assert(x.has(q));
        assert(y.has(q));
        assert(crate::conn::chal_same(crate::conn::known_path(x, q), y.path(q)));
        assert(crate::conn::chal_same(crate::conn::known_path(y, q), z.path(q)));
        assert(crate::path::past_wide(crate::conn::known_path(y, q).sent, d));
        let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@);
        if k < m.rx_log.len() {
            assert(b.rx_log.take(m.rx_log.len() as int)[k] == b.rx_log[k]);
            assert(answers(m.rx_log[k], d@));
            assert(got_resp(a, m, d));
        } else {
            assert(got_resp(m, b, d));
            if crate::path::sent_elsewhere(y, q, d) {
                lemma_elsewhere_before(x, y, q, d);
            }
        }
    }
}

/// A packet marked is one of those taken, with its frames.
proof fn lemma_marked_taken(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, k: int, f: SpecFrame)
    requires
        0 <= k < crate::rfc_conn::marked_pkts(path, now, sent, ps, took).len(),
        crate::rfc_conn::marked_pkts(path, now, sent, ps, took)[k].p.frames.contains(f),
    ensures
        crate::conn::taken_frames(ps, took).contains(f),
    decreases took.len(),
{
    let n = took.len() - 1;
    let a = crate::rfc_conn::marked_pkts(path, now, sent, ps, took.drop_last());
    let t = crate::conn::taken_frames(ps, took.drop_last());
    if k < a.len() {
        lemma_marked_taken(path, now, sent, ps, took.drop_last(), k, f);
        let i = choose|i: int| 0 <= i < t.len() && t[i] == f;
        assert(crate::conn::taken_frames(ps, took)[i] == f);
    } else {
        let fs = ps[n].frames;
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == f;
        assert(crate::conn::taken_frames(ps, took)[t.len() + i] == f);
    }
}

/// The gate passes a Handshake packet on the handshake's path alone, and moves nothing of the handshake's.
proof fn lemma_marks_hs(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        crate::conn::marks_run(v, path, len, first, ps, took, v2),
    ensures
        v2.hs == v.hs,
        took.len() == ps.len(),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake ==> path == v.hs.hs_path,
    decreases ps.len(),
{
    reveal(crate::conn::marks_run);
    if ps.len() > 0 {
        let m = choose|m: SpecConn| crate::conn::marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] crate::conn::packet_runs(
            m, path, len, first, ps.last(), v2) && took.last() == crate::conn::packet_taken(m, path, len, first, ps.last());
        lemma_marks_hs(v, path, len, first, ps.drop_last(), took.drop_last(), m);
        assert(v2.hs == m.hs) by {
            reveal(crate::conn::packet_runs);
            reveal(crate::conn::gate_moves);
        }
        assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake implies path == v.hs.hs_path by {
            if i < took.len() - 1 {
                assert(took.drop_last()[i] == took[i] && ps.drop_last()[i] == ps[i]);
            } else {
                super::conn_vocab::unfold::lemma_unfold_v_gate_spec(m, path, len, ps.last());
            }
        }
    }
}

/// ... so of the packets marked of a datagram that left the connection open.
proof fn lemma_marked_hs(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        b.v_phase_spec() is Open,
        crate::conn::conn_marked(a, b, path, len, ps, error, took),
    ensures
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake ==> path == a.hs.hs_path,
{
    reveal(crate::conn::conn_marked);
    if a.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(a, path, len, v0)
            && #[trigger] crate::conn::marks_from(v0, path, len, ps, n, v, b, error, took) && crate::conn::err_new(a, b, len, ps, n, error, took);
        lemma_marks_hs(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
        assert(v0.hs.hs_path == a.hs.hs_path);
        assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake implies path == a.hs.hs_path by {
            assert(i < n);
            assert(took.take(n)[i] == took[i] && ps.take(n)[i] == ps[i]);
        }
    }
}

/// A packet marked is one of those taken, of its kind.
proof fn lemma_marked_at(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, k: int)
    requires
        0 <= k < crate::rfc_conn::marked_pkts(path, now, sent, ps, took).len(),
    ensures
        ({
            let x = crate::rfc_conn::marked_pkts(path, now, sent, ps, took)[k];
            x.path == path && exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && x.p == ps[i]
        }),
    decreases took.len(),
{
    let n = took.len() - 1;
    let a = crate::rfc_conn::marked_pkts(path, now, sent, ps, took.drop_last());
    if k < a.len() {
        lemma_marked_at(path, now, sent, ps, took.drop_last(), k);
        let i = choose|i: int| 0 <= i < took.drop_last().len() && #[trigger] took.drop_last()[i] && a[k].p == ps[i];
        assert(took[i]);
    } else {
        assert(took[n]);
    }
}

/// `takes_fed` of a datagram's work, from what the connection says of the frames it took.
proof fn lemma_takes_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        b.v_dgram_took(a, path, ps, took),
        crate::rfc_conn::conn_took_logged(a, b, path, len, now, ps, error, took),
        b.v_phase_spec() is Open,
        b.hs == a.hs,
    ensures
        takes_fed(a, b),
{
    super::conn_vocab::unfold::lemma_unfold_v_dgram_took(b, a, path, ps, took);
    assert(crate::conn::conn_marked(a, b, path, len, ps, error, took) && b.rx_log == a.rx_log + crate::rfc_conn::marked_pkts(path,
        crate::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took)) by {
        reveal(crate::rfc_conn::conn_took_logged);
    }
    lemma_marked_hs(a, b, path, len, ps, error, took);
    let (x, z) = (a.paths.paths, b.paths.paths);
    let fs = crate::conn::taken_frames(ps, took);
    crate::conn::lemma_took_landed(x, z, a.hs.hs_path, path, fs);
    reveal(takes_fed);
    reveal(crate::conn::resp_landed);
    assert forall|q: PathId, d: [u8; 8]| z.has(q) && #[trigger] crate::path::takes(z.path(q), d) && got_resp(a, b, d)
        implies z.state_spec(q) is Validated || !crate::path::sole_taker(x, q, d) by {
        let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@);
        let (t, sent) = (crate::rfc_conn::rx_time(a, now), a.out_log.len());
        assert(b.rx_log[k] == crate::rfc_conn::marked_pkts(path, t, sent, ps, took)[k - a.rx_log.len()]);
        lemma_marked_taken(path, t, sent, ps, took, k - a.rx_log.len(), SpecFrame::PathResponse(d@));
    }
    assert(crate::conn::out_unanswered(x, z, fs)) by {
        reveal(crate::conn::paths_took);
    }
    assert forall|q: PathId, d: [u8; 8]| z.has(q) && #[trigger] crate::path::answers(z.path(q), d) && got_resp(a, b, d)
        implies crate::path::sent_elsewhere(x, q, d) by {
        let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@);
        let (t, sent) = (crate::rfc_conn::rx_time(a, now), a.out_log.len());
        assert(b.rx_log[k] == crate::rfc_conn::marked_pkts(path, t, sent, ps, took)[k - a.rx_log.len()]);
        lemma_marked_taken(path, t, sent, ps, took, k - a.rx_log.len(), SpecFrame::PathResponse(d@));
        assert(crate::conn::out_unanswered(x, z, fs));
        reveal(crate::conn::out_unanswered);
    }
    assert forall|q: PathId, d: [u8; 8]| z.has(q) && #[trigger] crate::path::past_wide(crate::conn::known_path(x, q).sent, d) && got_resp(a, b, d)
        && !crate::path::sent_elsewhere(x, q, d) implies z.path(q).mtu_ok by {
        let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && #[trigger] answers(b.rx_log[k], d@);
        let (t, sent) = (crate::rfc_conn::rx_time(a, now), a.out_log.len());
        assert(b.rx_log[k] == crate::rfc_conn::marked_pkts(path, t, sent, ps, took)[k - a.rx_log.len()]);
        lemma_marked_taken(path, t, sent, ps, took, k - a.rx_log.len(), SpecFrame::PathResponse(d@));
    }
    assert forall|k: int| a.rx_log.len() <= k < b.rx_log.len() && (#[trigger] b.rx_log[k]).p.kind is Handshake implies b.rx_log[k].path == a.hs.hs_path by {
        let (t, sent) = (crate::rfc_conn::rx_time(a, now), a.out_log.len());
        assert(b.rx_log[k] == crate::rfc_conn::marked_pkts(path, t, sent, ps, took)[k - a.rx_log.len()]);
        lemma_marked_at(path, t, sent, ps, took, k - a.rx_log.len());
    }
}

/// What backs `e` from `n` on backs it in the whole log.
pub proof fn lemma_backed_skip(l: Seq<RxPkt>, n: int, q: PathId, e: AmpEv)
    requires
        0 <= n <= l.len(),
        backed(l.skip(n), q, e),
    ensures
        backed(l, q, e),
{
    let m = l.skip(n);
    match e {
        AmpEv::Validated => {
            let k = choose|k: int| 0 <= k < m.len() && #[trigger] hs_on(m[k], q);
            assert(hs_on(l[n + k], q));
        },
        AmpEv::Answered(x) => {
            let k = choose|k: int| 0 <= k < m.len() && #[trigger] answers(m[k], x@);
            assert(answers(l[n + k], x@));
        },
        AmpEv::Used(x) => {
            let k = choose|k: int| 0 <= k < m.len() && #[trigger] came_under(m[k], q, x);
            assert(came_under(l[n + k], q, x));
        },
        _ => {},
    }
}

pub proof fn lemma_backed_more(l: Seq<RxPkt>, m: Seq<RxPkt>, q: PathId, e: AmpEv)
    requires
        backed(l, q, e),
        l.len() <= m.len(),
        m.take(l.len() as int) == l,
    ensures
        backed(m, q, e),
{
    assert forall|k: int| 0 <= k < l.len() implies #[trigger] l[k] == m[k] by {
        assert(m.take(l.len() as int)[k] == m[k]);
    }
    match e {
        AmpEv::Validated => {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] hs_on(l[k], q);
            assert(hs_on(m[k], q));
        },
        AmpEv::Answered(x) => {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] answers(l[k], x@);
            assert(answers(m[k], x@));
        },
        AmpEv::Used(x) => {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] came_under(l[k], q, x);
            assert(came_under(m[k], q, x));
        },
        _ => {},
    }
}

/// A call that leaves the paths and what was received alone.
pub proof fn lemma_fed_kept(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat)
    requires
        (b.rs is Some) == (a.rs is Some),
        b.out_log == a.out_log,
        a.now <= b.now,
        b.rx_log == a.rx_log,
        b.paths.paths == a.paths.paths,
        b.hs.hs_path == a.hs.hs_path,
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        crate::conn::conn_owed_kept(a, b),
        n == 0 || !(path matches Some(p) && b.paths.paths.has(p)),
    ensures
        conn_fed(a, b, path, n),
{
    super::echoes::lemma_echoes_kept(a, b);
    lemma_hs_still(a, b);
    assert(super::conn_counted::counted_fed(a, b, path, n)) by {
        reveal(super::conn_counted::counted_fed);
    }
    lemma_takes_kept(a, b);
    reveal(conn_fed);
    lemma_chals_still(a, b);
    assert(a.rx_log.take(a.rx_log.len() as int) =~= a.rx_log);
}

/// What was so of no path is so of any, none of whose bytes came.
pub proof fn lemma_fed_any(a: SpecConn, b: SpecConn, path: Option<PathId>)
    requires
        conn_fed(a, b, None, 0),
    ensures
        conn_fed(a, b, path, 0),
{
    reveal(conn_fed);
    super::conn_counted::lemma_counted_none(a, b, path);
    if b.rx_log.len() > a.rx_log.len() {
        assert(None == Some(b.rx_log[a.rx_log.len() as int].path));
    }
}

/// A datagram whose path the connection does not hold after it, and did not know before, left nothing.
pub proof fn lemma_fed_off(a: SpecConn, b: SpecConn, p: PathId, n: nat)
    requires
        conn_fed(a, b, Some(p), n),
        !a.paths.paths.ever(p),
        !b.paths.paths.has(p),
    ensures
        conn_fed(a, b, None, 0),
        b.rx_log.len() == a.rx_log.len(),
{
    reveal(conn_fed);
    super::conn_counted::lemma_counted_none(a, b, None);
}

/// A datagram whose path the connection does not hold after it counted nothing.
pub proof fn lemma_fed_unheld(a: SpecConn, b: SpecConn, p: PathId, n: nat)
    requires
        conn_fed(a, b, Some(p), n),
        !b.paths.paths.has(p),
    ensures
        conn_fed(a, b, Some(p), 0),
{
    reveal(conn_fed);
    super::conn_counted::lemma_counted_none(a, b, Some(p));
}

/// Histories grow over two stretches one after the other.
proof fn lemma_trs_grew(p: crate::path::Paths, q: crate::path::Paths, r: crate::path::Paths)
    requires
        forall|i: PathId| tr_grew(tr(p, i), #[trigger] tr(q, i)),
        forall|i: PathId| tr_grew(tr(q, i), #[trigger] tr(r, i)),
    ensures
        forall|i: PathId| tr_grew(tr(p, i), #[trigger] tr(r, i)),
{
    assert forall|i: PathId| tr_grew(tr(p, i), #[trigger] tr(r, i)) by {
        assert(tr_grew(tr(p, i), tr(q, i)));
        assert(tr_grew(tr(q, i), tr(r, i)));
        assert forall|m: int| 0 <= m < tr(p, i).len() implies #[trigger] tr(r, i)[m] == tr(p, i)[m] by {
            assert(tr(q, i)[m] == tr(p, i)[m]);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_fed_trans(a: SpecConn, b: SpecConn, c: SpecConn, path: Option<PathId>, n: nat, m: nat)
    requires
        conn_fed(a, b, path, n),
        conn_fed(b, c, path, m),
        // the path was there for the first, or that had no bytes to count
        n == 0 || (path matches Some(p) ==> c.paths.paths.has(p) ==> b.paths.paths.has(p)),
        // and only one of the two had bytes
        m == 0 || n == 0 && (path matches Some(p) ==> !b.paths.paths.has(p)),
    ensures
        conn_fed(a, c, path, n + m),
{
    reveal(conn_fed);
    if c.v_phase_spec() is Open {
        assert(b.v_phase_spec() is Open) by {
            reveal(super::echoes::echoes_fed);
        }
        lemma_takes_trans(a, b, c);
    }
    lemma_chals_trans(a, b, c);
    super::echoes::lemma_echoes_trans(a, b, c);
    assert(hs_fed(a, c)) by {
        reveal(super::echoes::echoes_fed);
        lemma_hs_trans(a, b, c);
    }
    let (p, q, r) = (a.paths.paths, b.paths.paths, c.paths.paths);
    let (la, lb, lc) = (a.rx_log, b.rx_log, c.rx_log);
    assert((c.v_phase_spec() is Open ==> b.v_phase_spec() is Open) && (b.v_phase_spec() is Open ==> a.v_phase_spec() is Open)) by {
        reveal(super::echoes::echoes_fed);
    }
    assert forall|i: PathId| !(a.v_phase_spec() is Open) && #[trigger] r.has(i) implies p.has(i) by {
        assert(q.has(i));
    }
    assert forall|i: PathId| c.v_phase_spec() is Open && #[trigger] r.has(i) && !p.has(i) implies lc.len() > la.len() by {
        if q.has(i) {
            assert(lb.len() > la.len());
        }
    }
    assert(lc.take(la.len() as int) =~= la) by {
        assert(lc.take(lb.len() as int).take(la.len() as int) =~= lc.take(la.len() as int));
    }
    assert forall|k: int| la.len() <= k < lc.len() implies path == Some((#[trigger] lc[k]).path) by {
        if k < lb.len() {
            assert(lc.take(lb.len() as int)[k] == lb[k]);
        }
    }
    assert forall|i: PathId| #[trigger] r.ever(i) implies p.ever(i) || path == Some(i) by {
        assert(q.ever(i) || path == Some(i));
    }
    lemma_trs_grew(p, q, r);
    assert(super::conn_counted::counted_fed(a, c, path, n + m)) by {
        super::conn_counted::lemma_counted_trans(a, b, c, path, n, m);
    }
    let (sb, sc) = (lb.skip(la.len() as int), lc.skip(la.len() as int));
    assert(sc.take(sb.len() as int) =~= sb) by {
        assert forall|k: int| 0 <= k < sb.len() implies #[trigger] sc[k] == sb[k] by {
            assert(lc.take(lb.len() as int)[k + la.len()] == lb[k + la.len()]);
        }
    }
    assert(sc.skip(sb.len() as int) =~= lc.skip(lb.len() as int));
    assert forall|i: PathId, m: int| tr(p, i).len() <= m < tr(r, i).len() implies !of_send(#[trigger] tr(r, i)[m]) && backed(sc, i, tr(r, i)[m]) by {
        assert(tr_grew(tr(q, i), tr(r, i)));
        if m < tr(q, i).len() {
            assert(tr(r, i)[m] == tr(q, i)[m]);
            assert(backed(sb, i, tr(q, i)[m]));
            lemma_backed_more(sb, sc, i, tr(q, i)[m]);
        } else {
            lemma_backed_skip(sc, sb.len() as int, i, tr(r, i)[m]);
        }
    }
    assert forall|i: PathId| #[trigger] p.ever(i) implies r.ever(i) by {
        assert(q.ever(i));
    }
    assert forall|i: PathId| #[trigger] r.has(i) implies p.has(i) || path == Some(i) && !p.ever(i) by {
        if q.has(i) {
        } else {
            assert(p.ever(i) ==> q.ever(i));
        }
    }
    assert forall|i: PathId| recv_sum(#[trigger] tr(r, i)) <= recv_sum(tr(p, i)) + if path == Some(i) { n + m } else { 0 } by {
        assert(recv_sum(tr(q, i)) <= recv_sum(tr(p, i)) + if path == Some(i) { n } else { 0 });
    }
}

pub proof fn lemma_fed_counted(a: SpecConn, b: SpecConn)
    requires
        conn_step_counted(a, b),
    ensures
        conn_fed(a, b, None, 0),
{
    lemma_fed_kept(a, b, None, 0);
}

pub proof fn lemma_fed_backlog(a: SpecConn, b: SpecConn)
    requires
        conn_step_backlog_step(a, b),
    ensures
        conn_fed(a, b, None, 0),
{
    lemma_fed_kept(a, b, None, 0);
}

pub proof fn lemma_fed_timeout(a: SpecConn, b: SpecConn, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_timeout(a, b, now, rand),
    ensures
        conn_fed(a, b, None, 0),
{
    assert(super::path_heard::claims_kept(a.paths.paths, b.paths.paths)) by {
        reveal(paths_step);
    }
    super::echoes::lemma_echoes_quiet(a, b);
    lemma_hs_still(a, b);
    assert forall|q: PathId| #[trigger] b.paths.paths.has(q) implies crate::conn::chal_same(crate::conn::known_path(a.paths.paths, q), b.paths.paths.path(q)) by {
        reveal(paths_step);
        assert(crate::conn::chal_same(crate::conn::known_path(a.paths.paths, q), crate::conn::known_path(b.paths.paths, q)));
    }
    super::conn_vocab::unfold::lemma_unfold_v_timed_out(b, a, now);
    lemma_takes_quiet(a, b);
    reveal(conn_fed);
    reveal(crate::conn::conn_rec_kept);
    reveal(paths_step);
    lemma_chals_still(a, b);
    assert(a.rx_log.take(a.rx_log.len() as int) =~= a.rx_log);
    let (p, q) = (a.paths.paths, b.paths.paths);
    assert forall|i: PathId| recv_sum(#[trigger] tr(q, i)) <= recv_sum(tr(p, i)) by {
        assert(tr_grew(tr(p, i), tr(q, i)));
        lemma_grew_quiet(tr(p, i), tr(q, i));
    }
    super::conn_counted::lemma_counted_none(a, b, None);
}

/// Packets none of which was processed leave the connection as it was.
proof fn lemma_none_taken(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        crate::conn::marks_run(v, path, len, first, ps, took, v2),
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i],
    ensures
        v2 == v,
    decreases ps.len(),
{
    reveal(crate::conn::marks_run);
    if ps.len() > 0 {
        let m = choose|m: SpecConn| crate::conn::marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] crate::conn::packet_runs(
            m, path, len, first, ps.last(), v2) && took.last() == crate::conn::packet_taken(m, path, len, first, ps.last());
        assert forall|i: int| 0 <= i < took.drop_last().len() implies !#[trigger] took.drop_last()[i] by {
            assert(!took[i]);
        }
        lemma_none_taken(v, path, len, first, ps.drop_last(), took.drop_last(), m);
        assert(!took[took.len() - 1]);
        reveal(crate::conn::packet_runs);
    }
}

/// A connection that is open after a datagram, and has its path since, logged a packet of it.
proof fn lemma_new_path_logged(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64, took: Seq<bool>)
    requires
        a.v_phase_spec() is Open,
        b.v_phase_spec() is Open,
        crate::conn::conn_frames_judged(a, b, path, len, ps, error),
        crate::rfc_conn::conn_took_logged(a, b, path, len, now, ps, error, took),
        b.paths.paths.has(path),
        !a.paths.paths.has(path),
    ensures
        b.rx_log.len() > a.rx_log.len(),
{
    super::conn_vocab::unfold::lemma_unfold_v_has_path(a, path);
    super::conn_vocab::unfold::lemma_unfold_v_has_path(b, path);
    if ps.len() == 0 {
        reveal(crate::conn::conn_frames_judged);
    } else if !took.contains(true) {
        assert(crate::conn::conn_marked(a, b, path, len, ps, error, took)) by {
            reveal(crate::rfc_conn::conn_took_logged);
        }
        reveal(crate::conn::conn_marked);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(a, path, len, v0)
            && #[trigger] crate::conn::marks_from(v0, path, len, ps, n, v, b, error, took) && crate::conn::err_new(a, b, len, ps, n, error, took);
        assert forall|i: int| 0 <= i < took.take(n).len() implies !#[trigger] took.take(n)[i] by {
            assert(took.contains(took[i]));
        }
        lemma_none_taken(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
        if n < ps.len() {
            reveal(crate::conn::packet_stops);
        }
    } else {
        reveal(crate::rfc_conn::conn_took_logged);
        let i = choose|i: int| 0 <= i < took.len() && took[i] == true;
        assert(crate::api_spec::path_by::taken_set(ps, took).contains(ps[i]));
        let _ = crate::rfc_conn::lemma_marked_has(path, crate::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took, ps[i]);
    }
}

/// A received datagram of `len` bytes.
pub proof fn lemma_fed_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        a.rs is Some,
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        conn_fed(a, b, Some(path), len as nat),
{
    lemma_fed_pass(a, b, path, len, packets, error, now, rand, true);
}

/// One pass over a datagram: a further one counts its bytes only on a path it adds.
pub proof fn lemma_fed_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        a.rs is Some,
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
        // a further pass is of an open connection (`pass_due`)
        first || a.v_phase_spec() is Open,
    ensures
        conn_fed(a, b, Some(path), if first || !a.paths.paths.ever(path) { len as nat } else { 0 }),
{
    let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] b.v_dgram_in(a, packets, took, error)
        && (b.v_phase_spec() is Open ==> b.v_dgram_took(a, path, packets, took)) && crate::rfc_conn::conn_took_logged(a, b, path, len, now, packets, error, took);
    super::conn_on::lemma_on_heard(a, b, path, len, packets, error, now, rand, first);
    assert(super::echoes::echoes_fed(a, b)) by {
        reveal(crate::rfc_conn::conn_took_logged);
        super::echoes::lemma_echoes_took(a, b, path, len, now, packets, error, took);
    }
    assert(len == 0 || !a.v_has_path(path) || !first && a.v_phase_spec() is Open ==> crate::conn::conn_owed_kept(a, b)) by {
        reveal(crate::conn::conn_frames_judged);
    }
    if b.v_phase_spec() is Open && b.paths.paths.has(path) && !a.paths.paths.has(path) {
        lemma_new_path_logged(a, b, path, len, packets, error, now, took);
    }
    assert(!(a.v_phase_spec() is Open) ==> b.paths.paths.ids() == a.paths.paths.ids()) by {
        reveal(crate::conn::conn_frames_judged);
    }
    let w = crate::conn::paths_in(b.v_rx_paths(a, len as nat, rand), first);
    let evs = choose|evs: Seq<crate::conn::RxRecEv>| #[trigger] crate::conn::rx_paths_ok(w, evs, path, packets, b.v_now_spec(), a.v_peer_ack_tp_spec());
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_rx_paths(b, a, len as nat, rand);
    assert((b.rs is Some) == (a.rs is Some)) by {
        reveal(crate::conn::conn_rec_kept);
    }
    let cx = crate::conn::RxCx { path, packets, now: b.v_now_spec(), tp: a.v_peer_ack_tp_spec(), at: a.paths.paths.active_spec(), len: len as nat, rand };
    if b.v_phase_spec() is Open {
        lemma_takes_datagram(a, b, path, len, now, packets, error, took);
    }
    super::conn_vocab::unfold::lemma_unfold_v_now_spec(b);
    lemma_fed_heard(a, b, len, error, now, took, evs, w.hs, cx, first);
}

/// ... from what the connection says of its paths and its log.
#[verifier::spinoff_prover]
proof fn lemma_fed_heard(a: SpecConn, b: SpecConn, len: usize, error: Option<(u64, SpecPlain)>, now: u64, took: Seq<bool>, evs: Seq<crate::conn::RxRecEv>,
    hs: PathId, cx: crate::conn::RxCx, first: bool)
    requires
        (b.rs is Some) == (a.rs is Some),
        b.out_log == a.out_log,
        a.now <= b.now,
        crate::rfc_conn::conn_took_logged(a, b, cx.path, len, now, cx.packets, error, took),
        paths_heard(a.paths.paths, b.paths.paths, evs, hs, cx, first),
        cx.len == len as nat,
        cx.now <= b.now,
        super::conn_paths::conn_paths_within(a, b, cx.path),
        super::conn_paths::conn_paths_fresh(a, b),
        super::echoes::echoes_fed(a, b),
        b.hs.hs_path == a.hs.hs_path,
        len == 0 || !a.v_has_path(cx.path) || !first && a.v_phase_spec() is Open ==> crate::conn::conn_owed_kept(a, b),
        first || a.v_phase_spec() is Open,
        b.v_phase_spec() is Open && b.paths.paths.has(cx.path) && !a.paths.paths.has(cx.path) ==> b.rx_log.len() > a.rx_log.len(),
        !(a.v_phase_spec() is Open) ==> b.paths.paths.ids() == a.paths.paths.ids(),
        first && a.v_has_path(cx.path) && !(a.v_phase_spec() is Draining) && !(a.v_phase_spec() is Closed) ==> crate::conn::recv_counted(
            a.v_amp_trace(cx.path), b.v_amp_trace(cx.path), cx.len),
        b.v_phase_spec() is Open ==> takes_fed(a, b),
    ensures
        conn_fed(a, b, Some(cx.path), if first || !a.paths.paths.ever(cx.path) { len as nat } else { 0 }),
{
    let (p, q) = (a.paths.paths, b.paths.paths);
    let (la, lb) = (a.rx_log, b.rx_log);
    crate::rfc_conn::lemma_took_held(a, b, cx.path, len, now, cx.packets, error, took);
    crate::rfc_conn::lemma_took_rx(a, b, cx.path, len, now, cx.packets, error, took);
    lemma_hs_took(a, b, cx.path, len, now, cx.packets, error, took);
    assert forall|i: PathId, m: int| tr(p, i).len() <= m < tr(q, i).len() implies !of_send(#[trigger] tr(q, i)[m]) && backed(
        lb.skip(la.len() as int),
        i,
        tr(q, i)[m],
    ) by {
        reveal(paths_heard);
        let e = tr(q, i)[m];
        assert(path_ev_ok(e, i, evs, hs, cx));
        if e is Validated || e is Answered || e is Used {
            let k = crate::rfc_conn::lemma_validated_by(a, b, cx.path, len, now, cx.packets, error, took, i, m);
            let s = lb.skip(la.len() as int);
            let z = k - la.len();
            assert(s[z] == lb[k] && lb[k].path == cx.path);
            match e {
                AmpEv::Answered(x) => assert(answers(s[z], x@)),
                AmpEv::Used(x) => assert(came_under(s[z], i, x)),
                _ => assert(hs_on(s[z], i)),
            }
            assert(backed(s, i, e));
        }
        assert(!of_send(e));
        assert(backed(lb.skip(la.len() as int), i, e));
    }
    assert forall|i: PathId, m: int| tr(p, i).len() <= m < tr(q, i).len() && (#[trigger] tr(q, i)[m]) is Started implies tr(q, i)[m]->Started_now <= b.now by {
        reveal(paths_heard);
        assert(path_ev_ok(tr(q, i)[m], i, evs, hs, cx));
    }
    assert forall|i: PathId| #[trigger] q.ever(i) implies p.ever(i) || i == cx.path by {
        reveal(paths_heard);
        reveal(crate::rfc_conn::conn_took_logged);
        reveal(super::path_by::paths_by);
        if !p.ever(i) {
            assert(tr(p, i).len() == 0);
            assert(tr(q, i)[0] is Recv);
            assert(path_ev_ok(tr(q, i)[0], i, evs, hs, cx));
        }
    }
    assert(chals_fed(a, b)) by {
        reveal(crate::rfc_conn::conn_took_logged);
        lemma_chals_heard(a, b, evs, hs, cx, crate::rfc_conn::rx_time(a, now), a.out_log.len(), took, first);
    }
    super::conn_vocab::unfold::lemma_unfold_v_has_path(a, cx.path);
    assert(super::conn_counted::counted_fed(a, b, Some(cx.path), if first || !a.paths.paths.ever(cx.path) { len as nat } else { 0 })) by {
        reveal(crate::rfc_conn::conn_took_logged);
        reveal(super::echoes::echoes_fed);
        super::conn_counted::lemma_counted_heard(a, b, evs, hs, cx.path, cx, super::path_by::taken_set(cx.packets, took), first);
    }
    reveal(paths_heard);
    reveal(conn_fed);
}

/// What the datagram's passes so far were fed, and one more.
proof fn lemma_fed_more(a: SpecConn, x: SpecConn, y: SpecConn, path: PathId, len: nat)
    requires
        conn_fed(a, x, Some(path), len),
        conn_fed(x, y, Some(path), if x.paths.paths.ever(path) { 0 } else { len }),
    ensures
        conn_fed(a, y, Some(path), len),
{
    if x.paths.paths.ever(path) {
        // the path was the connection's, so the pass takes up none under its id
        assert(y.paths.paths.has(path) ==> x.paths.paths.has(path)) by {
            reveal(conn_fed);
        }
        lemma_fed_trans(a, x, y, Some(path), len, 0);
    } else {
        // the first passes took up no path: they counted nothing on one
        assert(!x.paths.paths.has(path));
        lemma_fed_unheld(a, x, path, len);
        lemma_fed_trans(a, x, y, Some(path), 0, len);
    }
}

/// The passes over the packets behind the first in error.
pub proof fn lemma_fed_passes(a: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        a.rs is Some,
        w.d.len() <= usize::MAX,
        passes(w, m, off, kp, f, n, kp1, f1),
        conn_fed(a, m, Some(w.path), w.d.len()),
    ensures
        conn_fed(a, n, Some(w.path), w.d.len()),
{
    let inv = |x: SpecConn| conn_fed(a, x, Some(w.path), w.d.len());
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        lemma_fed_some(a, x, Some(w.path), w.d.len());
        let r = open_next_kp(w, z, k, g);
        lemma_fed_pass(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_fed_more(a, x, y, w.path, w.d.len());
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The whole of a received datagram's work (`pipeline::receive`).
pub proof fn lemma_fed_pipe(w: PassCx, a: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, c: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        a.rs is Some,
        w.d.len() <= usize::MAX,
        pipe_receive_rx(w, a, rx, kp, f, c, kp1, f1),
    ensures
        conn_fed(a, c, Some(w.path), w.d.len()),
{
    let (m, b) = choose|m: SpecConn, b: SpecConn| #[trigger] pipe_mid(w, a, rx, kp, f, m, b, c, kp1, f1);
    lemma_fed_datagram(a, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand);
    lemma_fed_passes(a, w, m, rx.end, kp, f, b, kp1, f1);
    if rx.reset_tail is Some {
        reveal(crate::conn::conn_rec_kept);
        lemma_fed_kept(b, c, Some(w.path), 0);
        lemma_fed_trans(a, b, c, Some(w.path), w.d.len(), 0);
    }
}

/// A trace that goes on has received no less.
pub proof fn lemma_recv_grew(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        tr_grew(a, b),
    ensures
        recv_sum(a) <= recv_sum(b),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] b.drop_last()[i] == a[i] by {
            assert(b[i] == a[i]);
        }
        lemma_recv_grew(a, b.drop_last());
    }
}

/// RFC 9000 §8.1: a datagram counts whole on its path, if the connection has the path and is neither draining nor closed, even when no
/// packet of it opens. The other side of `lemma_fed_datagram`.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
        a.v_has_path(path),
        !(a.v_phase_spec() is Draining),
        !(a.v_phase_spec() is Closed),
    ensures
        recv_sum(tr(a.paths.paths, path)) + len <= recv_sum(tr(b.paths.paths, path)),
{
    let (t0, t1) = (a.v_amp_trace(path), b.v_amp_trace(path));
    assert(recv_counted(t0, t1, len as nat));
    reveal(recv_counted);
    super::conn_vocab::unfold::lemma_unfold_v_amp_trace(a, path);
    super::conn_vocab::unfold::lemma_unfold_v_amp_trace(b, path);
    super::conn_vocab::unfold::lemma_unfold_v_has_path(a, path);
    assert(t1.take(t0.len() + 1 as int).drop_last() =~= t0);
    lemma_recv_grew(t1.take(t0.len() + 1 as int), t1);
    assert(tr(a.paths.paths, path) == t0);
}

/// The further passes take nothing from what a path counts as received.
pub proof fn lemma_counted_passes(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        m.rs is Some,
        w.d.len() <= usize::MAX,
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        n.rs is Some,
        recv_sum(tr(m.paths.paths, w.path)) <= recv_sum(tr(n.paths.paths, w.path)),
{
    let inv = |x: SpecConn| x.rs is Some && recv_sum(tr(m.paths.paths, w.path)) <= recv_sum(tr(x.paths.paths, w.path));
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        let r = open_next_kp(w, z, k, g);
        lemma_fed_pass(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        let a = if x.paths.paths.ever(w.path) { 0 } else { w.d.len() };
        lemma_fed_some(x, y, Some(w.path), a);
        lemma_fed_counts(x, y, Some(w.path), a, w.path);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// ... and so by the whole of a received datagram's work. The other side of `lemma_fed_pipe`.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_pipe(w: PassCx, a: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, c: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        a.rs is Some,
        w.d.len() <= usize::MAX,
        pipe_receive_rx(w, a, rx, kp, f, c, kp1, f1),
        a.v_has_path(w.path),
        !(a.v_phase_spec() is Draining),
        !(a.v_phase_spec() is Closed),
    ensures
        recv_sum(tr(a.paths.paths, w.path)) + w.d.len() <= recv_sum(tr(c.paths.paths, w.path)),
{
    let (m, b) = choose|m: SpecConn, b: SpecConn| #[trigger] pipe_mid(w, a, rx, kp, f, m, b, c, kp1, f1);
    lemma_counted_datagram(a, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand);
    lemma_fed_datagram(a, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand);
    lemma_fed_some(a, m, Some(w.path), w.d.len());
    lemma_counted_passes(w, m, rx.end, kp, f, b, kp1, f1);
    if rx.reset_tail is Some {
        reveal(crate::conn::conn_rec_kept);
    }
    lemma_fed_kept(b, c, Some(w.path), 0);
    lemma_fed_counts(b, c, Some(w.path), 0, w.path);
}

/// What a path counts as received is not taken back.
pub proof fn lemma_fed_counts(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat, p: PathId)
    requires
        conn_fed(a, b, path, n),
    ensures
        recv_sum(tr(a.paths.paths, p)) <= recv_sum(tr(b.paths.paths, p)),
{
    reveal(conn_fed);
    assert(tr_grew(tr(a.paths.paths, p), tr(b.paths.paths, p)));
    lemma_recv_grew(tr(a.paths.paths, p), tr(b.paths.paths, p));
}

pub proof fn lemma_fed_some(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat)
    requires
        conn_fed(a, b, path, n),
        a.rs is Some,
    ensures
        b.rs is Some,
{
    reveal(conn_fed);
}

// ---- One poll.

/// What one poll does with the close: none goes while the connection is open; a closing one sends its close only if it owes it, and then owes
/// none; and a poll that sends nothing owes none anew (RFC 9000 §10.2.1).
#[verifier::opaque]
pub open spec fn close_polled(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    match r {
        Some(d) => {
            &&& a.v_phase_spec() is Open ==> crate::conn::no_close(d)
            &&& a.v_phase_spec() is Open || a.v_phase_spec() is Closing && a.lc.lc.owed_spec() && b.v_phase_spec() is Closing && !b.lc.lc.owed_spec()
        },
        None => crate::conn::conn_owed_kept(a, b),
    }
}

/// One poll's step: nothing was received, what went is in the log, the datagram's path has its PATH frames and its bytes, what it answered is owed no more, and no path came or went.
pub open spec fn conn_polled(a: SpecConn, b: SpecConn, r: Option<SpecOutDatagram>, now: u64) -> bool {
    a.now <= b.now && super::echoes::echoes_out(a, b, r) && close_polled(a, b, r) && (b.v_phase_spec() is Open ==> a.v_phase_spec() is Open) && b.hs.hs_path == a.hs.hs_path && b.rx_log == a.rx_log && b.out_log == (match r {
        Some(d) => a.out_log.push(d),
        None => a.out_log,
    }) && super::conn_paths::conn_paths_kept(a, b) && paths_sent(a.paths.paths, b.paths.paths, r, now)
        && (forall|q: PathId| #[trigger] b.paths.paths.has(q) == a.paths.paths.has(q)) && b.hs.hs_path == a.hs.hs_path
}

pub proof fn lemma_fed_poll(a: SpecConn, b: SpecConn, now: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(a, b, now, r),
    ensures
        conn_polled(a, b, r, b.now),
{
    reveal(close_polled);
    super::conn_vocab::unfold::lemma_unfold_v_out_log(a);
    super::conn_vocab::unfold::lemma_unfold_v_out_log(b);
    if let Some(d) = r {
        let n = out_datagram_len(d);
        super::conn_vocab::unfold::lemma_unfold_v_close_sent(b, a, n);
        super::conn_vocab::unfold::lemma_unfold_v_transmit_ok(a, b, d);
        super::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
        super::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
        a.lc.lc.lemma_may_owed(n as u64);
    }
}

// ---- What a path's history keeps.

/// RFC 9000 §8.1: once a Handshake packet was processed, the address of the handshake's path is validated (in `conn_inv`).
#[verifier::opaque]
pub open spec fn hs_validated(c: SpecConn) -> bool {
    (exists|k: int| 0 <= k < c.rx_log.len() && (#[trigger] c.rx_log[k]).p.kind is Handshake) ==> crate::amp::validated_in(tr(c.paths.paths, c.hs.hs_path))
}

/// ... which follows from what the connection keeps.
pub proof fn lemma_hs_validated(c: SpecConn)
    requires
        crate::api_spec::road::road_ok(c),
        c.v_phase_spec() is Open ==> crate::api_spec::acks::got_tied(c),
    ensures
        c.v_phase_spec() is Open ==> hs_validated(c),
{
    reveal(crate::api_spec::road::road_ok);
    reveal(hs_validated);
    if c.v_phase_spec() is Open && exists|k: int| 0 <= k < c.rx_log.len() && (#[trigger] c.rx_log[k]).p.kind is Handshake {
        let k = choose|k: int| 0 <= k < c.rx_log.len() && (#[trigger] c.rx_log[k]).p.kind is Handshake;
        super::acks::lemma_got_at(c, k);
        super::conn_vocab::unfold::lemma_unfold_v_recv(c, PacketKind::Handshake);
        assert(c.spaces.recv_h.received_pns().contains(c.rx_log[k].p.pn));
    }
}

/// Every path's history is within the limit at every point, and each event was allowed when it happened; the connection has its recovery, and
/// its path table keeps its invariant (each path is what its history made of it, `Paths::lemma_wf`; no slot refuses an ID unused, `lemma_next_used`).
#[verifier::opaque]
pub open spec fn trs_lawful(c: SpecConn) -> bool {
    &&& c.rs is Some
    &&& c.paths.paths.wf()
    &&& forall|q: PathId| amp_ok(#[trigger] tr(c.paths.paths, q)) && run_may(tr(c.paths.paths, q))
    // each challenge it started is one of those drawn (`Paths::chals`)
    &&& forall|q: PathId| starts_kept(#[trigger] tr(c.paths.paths, q), c.paths.paths.chals(q))
}

/// Nothing happened yet on any path.
pub proof fn lemma_lawful_none()
    ensures
        amp_ok(Seq::<AmpEv>::empty()),
        run_may(Seq::<AmpEv>::empty()),
{
    let t = Seq::<AmpEv>::empty();
    assert forall|i: int| #![trigger t.take(i)] 0 <= i <= t.len() && !validated_in(t.take(i)) implies sent_sum(t.take(i)) <= 3 * recv_sum(t.take(i)) by {
        assert(t.take(i) =~= t);
    }
}

/// Events of a send that are not the bytes count nothing and validate nothing.
proof fn lemma_unspent(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|i: int| t.len() <= i < u.len() ==> (#[trigger] u[i]) is Echoed || u[i] is Asked,
    ensures
        sent_sum(u) == sent_sum(t),
        recv_sum(u) == recv_sum(t),
        validated_in(u) == validated_in(t),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        assert(u[u.len() - 1] is Echoed || u[u.len() - 1] is Asked);
        let d = u.drop_last();
        assert forall|i: int| t.len() <= i < d.len() implies (#[trigger] d[i]) is Echoed || d[i] is Asked by {
            assert(d[i] == u[i]);
        }
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] d[i] == t[i] by {
            assert(u[i] == t[i]);
        }
        lemma_unspent(t, d);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// A datagram sent, by the history of its path: its bytes count once, and if the path was not validated they are within the limit.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_counts(a: SpecConn, b: SpecConn, d: SpecOutDatagram, now: u64)
    requires
        conn_polled(a, b, Some(d), now),
        trs_lawful(b),
    ensures
        ({
            let (t, u, n) = (tr(a.paths.paths, d.path), tr(b.paths.paths, d.path), out_datagram_len(d));
            &&& sent_sum(u) == sent_sum(t) + n
            &&& recv_sum(u) == recv_sum(t)
            &&& validated_in(u) == validated_in(t)
            &&& !validated_in(t) ==> sent_sum(t) + n <= 3 * recv_sum(t)
        }),
{
    reveal(paths_sent);
    reveal(trs_lawful);
    let (t, u, fs) = (tr(a.paths.paths, d.path), tr(b.paths.paths, d.path), path_frames(d));
    let x = u.drop_last();
    assert(u.last() == AmpEv::Sent(out_datagram_len(d)));
    assert forall|i: int| t.len() <= i < x.len() implies (#[trigger] x[i]) is Echoed || x[i] is Asked by {
        let j = i - t.len();
        assert(frame_out(u[t.len() + j], fs[j], now, out_datagram_len(d)));
    }
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] x[i] == t[i] by {
        assert(u[i] == t[i]);
    }
    lemma_unspent(t, x);
    assert(amp_ok(u));
    assert(u.take(u.len() as int) =~= u);
}

/// A PATH_CHALLENGE its path's history has after a poll was there before, or is a frame of the datagram.
pub proof fn lemma_poll_asked(a: SpecConn, b: SpecConn, d: SpecOutDatagram, now: u64, i: int)
    requires
        conn_polled(a, b, Some(d), now),
        tr(a.paths.paths, d.path).len() <= i < tr(b.paths.paths, d.path).len(),
        tr(b.paths.paths, d.path)[i] is Asked,
    ensures
        d.packets.len() == 1,
        d.packets[0].frames.contains(SpecFrame::PathChallenge(tr(b.paths.paths, d.path)[i]->Asked_data@)),
        tr(b.paths.paths, d.path)[i]->Asked_padded == (out_datagram_len(d) == 1200),
{
    reveal(paths_sent);
    let (t, u, fs) = (tr(a.paths.paths, d.path), tr(b.paths.paths, d.path), path_frames(d));
    assert(u.last() is Sent);
    let j = i - t.len();
    assert(frame_out(u[t.len() + j], fs[j], now, out_datagram_len(d)));
    assert(d.packets[0].frames[j] == fs[j]);
}

/// `conn_fed` refuses a validation with no packet behind it, a count of more bytes than came, a send, and a path from nowhere.
pub proof fn lemma_fed_rejects(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat, q: PathId, m: int)
    requires
        tr(a.paths.paths, q).len() <= m < tr(b.paths.paths, q).len(),
    ensures
        tr(b.paths.paths, q)[m] is Validated && b.rx_log.len() == 0 ==> !conn_fed(a, b, path, n),
        tr(b.paths.paths, q)[m] is Answered && b.rx_log.len() == 0 ==> !conn_fed(a, b, path, n),
        of_send(tr(b.paths.paths, q)[m]) ==> !conn_fed(a, b, path, n),
        recv_sum(tr(b.paths.paths, q)) > recv_sum(tr(a.paths.paths, q)) + n ==> !conn_fed(a, b, path, n),
        path != Some(q) && recv_sum(tr(b.paths.paths, q)) > recv_sum(tr(a.paths.paths, q)) ==> !conn_fed(a, b, path, n),
        path != Some(q) && b.paths.paths.ever(q) && !a.paths.paths.ever(q) ==> !conn_fed(a, b, path, n),
{
    reveal(conn_fed);
}

/// `trs_lawful` refuses three times too much.
pub proof fn lemma_lawful_rejects(c: SpecConn, q: PathId)
    requires
        !validated_in(tr(c.paths.paths, q)),
        sent_sum(tr(c.paths.paths, q)) > 3 * recv_sum(tr(c.paths.paths, q)),
    ensures
        !trs_lawful(c),
{
    reveal(trs_lawful);
    let t = tr(c.paths.paths, q);
    assert(t.take(t.len() as int) =~= t);
}

} // verus!

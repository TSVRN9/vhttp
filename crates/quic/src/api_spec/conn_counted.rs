//! RFC 9000 §8.1: the bytes of a datagram that came on a path are counted there, all of them. `conn_fed` says that no more are, so
//! the room a path has is what the client's bytes give it: neither more, nor less (§8.2.1: a PATH_CHALLENGE goes in 1200 bytes unless
//! that room does not allow it).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_step::conn_step_poll_transmit;
use super::conn_view::SpecConn;
use super::path_heard::{path_ev_ok, paths_heard, tr, tr_grew};
use crate::amp::{recv_sum, sent_sum, AmpEv};
#[cfg(verus_keep_ghost)]
use crate::conn::recv_counted;
use crate::conn::{RxCx, RxRecEv};
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use crate::datagram::out_packet_wf;
#[cfg(verus_keep_ghost)]
use crate::path::Paths;

verus! {

/// From `a` to `b`, if it is still open and has the datagram's path, at least `n` bytes more are counted there. A path may be added by the
/// second reading of a datagram, the handshake having completed in between: that reading counts it (`pipe_step::again_len`).
#[verifier::opaque]
pub open spec fn counted_fed(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat) -> bool {
    path matches Some(p) ==> {
        &&& b.v_phase_spec() is Open && b.paths.paths.has(p) ==> recv_sum(tr(b.paths.paths, p)) >= recv_sum(tr(a.paths.paths, p)) + n
        // so does a path held by a connection that could still send (§10.2.1: a closing one counts too)
        &&& !(a.v_phase_spec() is Draining) && !(a.v_phase_spec() is Closed) && a.paths.paths.has(p) && b.paths.paths.has(p) ==> recv_sum(tr(b.paths.paths, p))
            >= recv_sum(tr(a.paths.paths, p)) + n
        // a path the datagram added counts it, also where the same datagram ended the connection
        &&& b.paths.paths.has(p) && !a.paths.paths.has(p) ==> recv_sum(tr(b.paths.paths, p)) >= n
    }
}

/// A history that goes on counts no less.
pub proof fn lemma_sum_grew(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        tr_grew(a, b),
    ensures
        recv_sum(b) >= recv_sum(a),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] d[i] == a[i] by {
            assert(b[i] == a[i]);
        }
        lemma_sum_grew(a, d);
    }
}

/// No bytes: nothing to count.
pub proof fn lemma_counted_none(a: SpecConn, b: SpecConn, path: Option<PathId>)
    requires
        forall|i: PathId| tr_grew(tr(a.paths.paths, i), #[trigger] tr(b.paths.paths, i)),
    ensures
        counted_fed(a, b, path, 0),
{
    reveal(counted_fed);
    if let Some(p) = path {
        lemma_sum_grew(tr(a.paths.paths, p), tr(b.paths.paths, p));
    }
}

pub proof fn lemma_counted_trans(a: SpecConn, b: SpecConn, c: SpecConn, path: Option<PathId>, n: nat, m: nat)
    requires
        counted_fed(a, b, path, n),
        counted_fed(b, c, path, m),
        c.v_phase_spec() is Open ==> b.v_phase_spec() is Open,
        n == 0 || (path matches Some(p) ==> c.paths.paths.has(p) ==> b.paths.paths.has(p)),
        // one of the two counted nothing; if the second did, the first took up no path
        m == 0 || n == 0 && (path matches Some(p) ==> !b.paths.paths.has(p)),
        forall|i: PathId| #[trigger] a.paths.paths.has(i) ==> b.paths.paths.has(i),
        forall|i: PathId| tr_grew(tr(a.paths.paths, i), #[trigger] tr(b.paths.paths, i)),
        forall|i: PathId| tr_grew(tr(b.paths.paths, i), #[trigger] tr(c.paths.paths, i)),
    ensures
        counted_fed(a, c, path, n + m),
{
    reveal(counted_fed);
    if let Some(p) = path {
        lemma_sum_grew(tr(a.paths.paths, p), tr(b.paths.paths, p));
        lemma_sum_grew(tr(b.paths.paths, p), tr(c.paths.paths, p));
    }
}

/// A datagram received: the path was held, and `on_datagram` counted it, or it is new, and its history begins with the datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_heard(a: SpecConn, b: SpecConn, evs: Seq<RxRecEv>, hs: PathId, by: PathId, cx: RxCx, src: ISet<crate::datagram::SpecPlain>, first: bool)
    requires
        paths_heard(a.paths.paths, b.paths.paths, evs, hs, cx, first),
        super::path_by::paths_by(a.paths.paths, b.paths.paths, by, src),
        super::conn_paths::conn_paths_fresh(a, b),
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        first && a.v_has_path(cx.path) && !(a.v_phase_spec() is Draining) && !(a.v_phase_spec() is Closed) ==> recv_counted(
            a.v_amp_trace(cx.path), b.v_amp_trace(cx.path), cx.len),
    ensures
        counted_fed(a, b, Some(cx.path), if first || !a.paths.paths.ever(cx.path) { cx.len } else { 0 }),
{
    reveal(counted_fed);
    let (p, q, x) = (a.paths.paths, b.paths.paths, cx.path);
    super::conn_vocab::unfold::lemma_unfold_v_has_path(a, x);
    super::conn_vocab::unfold::lemma_unfold_v_amp_trace(a, x);
    super::conn_vocab::unfold::lemma_unfold_v_amp_trace(b, x);
    if q.has(x) {
        let (t, u) = (tr(p, x), tr(q, x));
        if p.has(x) {
            if !first && p.ever(x) {
                reveal(paths_heard);
                assert(tr_grew(t, u));
                lemma_sum_grew(t, u);
            } else if !(a.v_phase_spec() is Draining) && !(a.v_phase_spec() is Closed) {
                reveal(recv_counted);
                lemma_after(t, u, cx.len);
            }
        } else {
            reveal(paths_heard);
            reveal(super::path_by::paths_by);
            assert(!p.ever(x));
            assert(q.ever(x));
            assert(t.len() == 0);
            assert(path_ev_ok(u[0], x, evs, hs, cx));
            assert(u.take(1) =~= t.push(AmpEv::Recv(cx.len)));
            lemma_after(t, u, cx.len);
        }
    }
}

proof fn lemma_after(t: Seq<AmpEv>, u: Seq<AmpEv>, n: nat)
    requires
        u.len() > t.len(),
        u.take(t.len() as int + 1) == t.push(AmpEv::Recv(n)),
    ensures
        recv_sum(u) >= recv_sum(t) + n,
{
    let v = t.push(AmpEv::Recv(n));
    assert(v.drop_last() =~= t);
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] u[i] == v[i] by {
        assert(u.take(t.len() as int + 1)[i] == v[i]);
    }
    lemma_sum_grew(v, u);
}

/// ... of an open one.
#[verifier::spinoff_prover]
proof fn lemma_path_phase(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
        crate::conn::carries_path_frame(d),
    ensures
        o.v_phase_spec() is Open,
{
    let (i, j) = choose|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && (#[trigger] d.packets[i].frames[j] is PathChallenge
            || d.packets[i].frames[j] is PathResponse);
    assert(!crate::conn::only_close(d));
    super::conn_vocab::unfold::lemma_unfold_v_phase_spec(o);
    assert(out_packet_wf(d.packets[i], v.v_sent(d.packets[i].kind).largest_acked_spec()));
    assert(d.packets[i].kind is OneRtt);
}

/// `lemma_path_sized`'s first half (split for the rlimit): such a datagram is of an open connection, on a path it holds.
#[verifier::spinoff_prover]
proof fn lemma_path_open(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
        crate::conn::carries_path_frame(d),
    ensures
        o.v_phase_spec() is Open,
        o.paths.paths.has(d.path),
{
    lemma_path_phase(o, v, now, d);
    let (i, j) = choose|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && (#[trigger] d.packets[i].frames[j] is PathChallenge
            || d.packets[i].frames[j] is PathResponse);
    // Of P14 only that the path is held: its clause about the other holders stays out of the query (rlimit).
    assert(v.paths.paths.has(d.path)) by {
        super::conn_vocab::unfold::lemma_unfold_v_dcid_unshared(v, d);
        super::conn_vocab::unfold::lemma_unfold_v_dcid_held(v, d.path, d.packets[i].dcid);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
//# to at least the smallest allowed maximum datagram size of 1200 bytes,
//# unless the anti-amplification limit for the path does not permit
//# sending a datagram of this size.
/// A datagram with a PATH_CHALLENGE or a PATH_RESPONSE is of an open connection, on a path it holds, and has 1200 bytes, or the path's history
/// has no room for them and nothing sent.
#[verifier::spinoff_prover]
pub proof fn lemma_path_sized(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
        super::conn_fed::trs_lawful(o),
        crate::conn::carries_path_frame(d),
    ensures
        o.v_phase_spec() is Open,
        o.paths.paths.has(d.path),
        out_datagram_len(d) == 1200 || crate::amp::lacks_room(tr(o.paths.paths, d.path), 1200) && sent_sum(tr(o.paths.paths, d.path)) == 0,
{
    super::conn_fed::lemma_fed_poll(o, v, now, Some(d));
    lemma_path_open(o, v, now, d);
    super::conn_vocab::unfold::lemma_unfold_v_budget_at(o, d.path);
    super::conn_vocab::unfold::lemma_unfold_v_sent_at(o, d.path);
    if out_datagram_len(d) != 1200 {
        reveal(super::conn_fed::trs_lawful);
        o.paths.paths.lemma_lacks_room(d.path, 1200);
    }
}

/// It refuses a datagram left uncounted on a path held.
pub proof fn lemma_uncounted_rejects(a: SpecConn, b: SpecConn, p: PathId, n: nat)
    requires
        a.paths.paths.has(p) && b.paths.paths.has(p),
        b.v_phase_spec() is Open,
        n > 0,
        tr(b.paths.paths, p) == tr(a.paths.paths, p),
    ensures
        !counted_fed(a, b, Some(p), n),
{
    reveal(counted_fed);
}

} // verus!

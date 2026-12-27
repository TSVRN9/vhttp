//! RFC 9000 §8.1: the bytes of a datagram that came on a path are counted there, all of them. `conn_fed` says that no more are, so
//! the room a path has is what the client's bytes give it: neither more, nor less (§8.2.1: a PATH_CHALLENGE goes in 1200 bytes unless
//! that room does not allow it).
use vstd::prelude::*;

use super::conn_view::SpecConn;
use super::path_heard::{path_ev_ok, paths_heard, tr, tr_grew};
use crate::amp::{recv_sum, AmpEv};
#[cfg(verus_keep_ghost)]
use crate::conn::recv_counted;
use crate::conn::{RxCx, RxRecEv};
use crate::datagram::PathId;
#[cfg(verus_keep_ghost)]
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

/// Datagrams on `p` count in `a`: it has the path, or its handshake is complete, so that a packet from there may make it one.
pub open spec fn takes_on(a: SpecConn, p: PathId) -> bool {
    a.paths.paths.has(p) || a.v_live(PacketKind::OneRtt)
}

/// From `a` to `b`, if it is still open and has the datagram's path, at least `n` bytes more are counted there. A path that a second
/// reading of the datagram added, the handshake having completed in between, is left out: the first reading counted nothing there.
#[verifier::opaque]
pub open spec fn counted_fed(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat) -> bool {
    path matches Some(p) ==> b.v_phase_spec() is Open && b.paths.paths.has(p) && takes_on(a, p) ==> recv_sum(tr(b.paths.paths, p)) >= recv_sum(
        tr(a.paths.paths, p),
    ) + n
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
        path matches Some(p) ==> c.paths.paths.has(p) && takes_on(a, p) ==> b.paths.paths.has(p),
    ensures
        counted_fed(a, c, path, n + m),
{
    reveal(counted_fed);
}

/// A datagram received: the path was held, and `on_datagram` counted it, or it is new, and its history begins with the datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_heard(a: SpecConn, b: SpecConn, evs: Seq<RxRecEv>, hs: PathId, by: PathId, cx: RxCx, src: ISet<crate::datagram::SpecPlain>)
    requires
        paths_heard(a.paths.paths, b.paths.paths, evs, hs, cx, true),
        super::path_by::paths_by(a.paths.paths, b.paths.paths, by, src),
        super::conn_paths::conn_paths_fresh(a, b),
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        a.v_has_path(cx.path) && a.v_phase_spec() is Open ==> recv_counted(a.v_amp_trace(cx.path), b.v_amp_trace(cx.path), cx.len),
    ensures
        counted_fed(a, b, Some(cx.path), cx.len),
{
    reveal(counted_fed);
    let (p, q, x) = (a.paths.paths, b.paths.paths, cx.path);
    super::conn_vocab::unfold::lemma_unfold_v_has_path(a, x);
    super::conn_vocab::unfold::lemma_unfold_v_amp_trace(a, x);
    super::conn_vocab::unfold::lemma_unfold_v_amp_trace(b, x);
    if b.v_phase_spec() is Open && q.has(x) {
        let (t, u) = (tr(p, x), tr(q, x));
        if p.has(x) {
            reveal(recv_counted);
            lemma_after(t, u, cx.len);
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

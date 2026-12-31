//! RFC 9000 §8.1: why a CONNECTION_CLOSE may wait until the closing period is over. What an address may be sent is limited only until it is
//! validated, and the first Handshake packet processed validates the handshake's. So a closing connection whose close is held back on
//! that path (`lemma_held_back`) received no Handshake packet, and the one that closed it, which is not recorded, is not one either
//! (`hs_logged`, in `conn_inv`).
//!
//! And §9: the handshake's path is the one path a connection has until the handshake is complete (`one_path`).
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::{lemma_unfold_v_budget_at, lemma_unfold_v_dgram_in, lemma_unfold_v_phase_spec, lemma_unfold_v_recv};
#[cfg(verus_keep_ghost)]
use super::refusals::{got_pns, lemma_got_pns, rec_of, rec_tied};
#[cfg(verus_keep_ghost)]
use crate::api_spec::acks::rx_has;
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use super::conn_paths::{conn_paths_sent, conn_paths_timed};
#[cfg(verus_keep_ghost)]
use super::path_heard::{paths_sent, paths_step, tr, tr_grew, tr_same};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_took_logged, marked_pkts};
use vstd::prelude::*;

verus! {

/// The handshake's path is validated.
pub open spec fn hs_valid(v: SpecConn) -> bool {
    v.paths.paths.state_spec(v.hs.hs_path) is Validated
}

/// RFC 9000 §8.1: what a datagram leaves of the handshake's path. A connection it closed that has no Initial space left has that
/// path validated or a Handshake packet recorded: the one that closed it, which is not recorded, validates it too. And no
/// datagram takes a validation back (`Connection::shut_proved`, over the view).
pub open spec fn shut_proved(o: SpecConn, n: SpecConn) -> bool {
    &&& o.v_phase_spec() is Open && n.v_phase_spec() is Closing && !n.v_live(PacketKind::Initial) && !n.live.complete ==> hs_valid(n)
        || n.spaces.recv_h.received_pns() != Set::<u64>::empty()
    &&& !(o.v_phase_spec() is Open) && hs_valid(o) ==> hs_valid(n)
}

/// Of a closing connection: if a packet it received is a Handshake packet, one is recorded or the handshake's path is validated.
#[verifier::opaque]
pub open spec fn hs_logged(v: SpecConn) -> bool {
    v.v_phase_spec() is Closing ==> forall|j: int|
        0 <= j < v.rx_log.len() && (#[trigger] v.rx_log[j]).p.kind is Handshake ==> v.spaces.recv_h.received_pns() != Set::<u64>::empty()
            || hs_valid(v)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9
//# The design of QUIC relies on endpoints retaining a stable address for
//# the duration of the handshake.
/// Until the handshake is complete the connection's one path is the handshake's.
#[verifier::opaque]
pub open spec fn one_path(v: SpecConn) -> bool {
    !v.live.complete ==> forall|q: PathId| #[trigger] v.paths.paths.has(q) ==> q == v.hs.hs_path
}

/// Loss recovery has a controller for the slot of each path held, and for no other.
#[verifier::opaque]
pub open spec fn rec_paths(v: SpecConn) -> bool {
    forall|s: PathId| #[trigger] super::evict::slots(v.paths.paths.ids()).contains(s) <==> v.ld.now_state().v.cc.contains_key(s)
}

/// A path's history only goes on, and with it its validation (RFC 9000 §8.1).
proof fn lemma_valid_on(a: Paths, b: Paths, q: PathId)
    requires
        a.wf() && b.wf(),
        a.has(q) && b.has(q),
        tr_grew(tr(a, q), tr(b, q)),
        a.state_spec(q) is Validated,
    ensures
        b.state_spec(q) is Validated,
{
    a.lemma_wf();
    b.lemma_wf();
    assert(a.ever(q) && b.ever(q));
    crate::amp::lemma_valid_grew(a.amp_trace(q), b.amp_trace(q));
}

/// A send takes no validation back.
pub proof fn lemma_valid_sent(o: SpecConn, n: SpecConn, r: Option<SpecOutDatagram>)
    requires
        o.paths.paths.wf() && n.paths.paths.wf(),
        o.paths.paths.has(o.hs.hs_path) && n.paths.paths.has(n.hs.hs_path),
        n.hs.hs_path == o.hs.hs_path,
        conn_paths_sent(o, n, r),
    ensures
        hs_valid(o) ==> hs_valid(n),
{
    let (a, b, q) = (o.paths.paths, n.paths.paths, o.hs.hs_path);
    assert(tr_grew(tr(a, q), tr(b, q))) by {
        reveal(paths_sent);
        reveal(tr_same);
    }
    if hs_valid(o) {
        lemma_valid_on(a, b, q);
    }
}

/// Nor does the timer.
pub proof fn lemma_valid_timed(o: SpecConn, n: SpecConn)
    requires
        o.paths.paths.wf() && n.paths.paths.wf(),
        o.paths.paths.has(o.hs.hs_path) && n.paths.paths.has(n.hs.hs_path),
        n.hs.hs_path == o.hs.hs_path,
        conn_paths_timed(o, n),
    ensures
        hs_valid(o) ==> hs_valid(n),
{
    let (a, b, q) = (o.paths.paths, n.paths.paths, o.hs.hs_path);
    assert(tr_grew(tr(a, q), tr(b, q))) by {
        reveal(paths_step);
    }
    if hs_valid(o) {
        lemma_valid_on(a, b, q);
    }
}

/// An open one records every packet (`rec_tied`).
proof fn lemma_open_logged(v: SpecConn, j: int)
    requires
        rec_tied(v),
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.kind is Handshake,
    ensures
        v.v_recv(PacketKind::Handshake).received_pns().contains(v.rx_log[j].p.pn),
{
    reveal(rec_tied);
    let k = PacketKind::Handshake;
    assert(rec_of(v.v_recv(k), v.rx_log, v.out_log, k));
    assert(rx_has(v.rx_log, k, v.rx_log[j].p.pn));
    lemma_got_pns(v.rx_log, k, v.rx_log[j].p.pn);
}

/// A step that receives nothing.
pub proof fn lemma_hs_kept(o: SpecConn, n: SpecConn)
    requires
        hs_logged(o),
        o.v_phase_spec() is Open ==> rec_tied(o),
        n.v_phase_spec() is Closing ==> {
            &&& o.v_phase_spec() is Open || o.v_phase_spec() is Closing
            &&& n.rx_log == o.rx_log
            &&& n.spaces.recv_h.received_pns() == o.spaces.recv_h.received_pns()
        },
        o.v_phase_spec() is Closing && n.v_phase_spec() is Closing && hs_valid(o) ==> hs_valid(n),
    ensures
        hs_logged(n),
{
    reveal(hs_logged);
    if n.v_phase_spec() is Closing && o.v_phase_spec() is Open {
        assert forall|j: int| 0 <= j < n.rx_log.len() && (#[trigger] n.rx_log[j]).p.kind is Handshake implies n.spaces.recv_h.received_pns()
            != Set::<u64>::empty() || hs_valid(n) by {
            assert(o.rx_log[j] == n.rx_log[j]);
            lemma_open_logged(o, j);
            lemma_unfold_v_recv(o, PacketKind::Handshake);
        }
    }
}

/// The packets that `took` marks, in their order: each but the last is before another that is marked.
proof fn lemma_marked_before(path: PathId, t: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, m: int) -> (i: int)
    requires
        0 <= m < marked_pkts(path, t, sent, ps, took).len(),
    ensures
        0 <= i < took.len(),
        took[i],
        marked_pkts(path, t, sent, ps, took)[m].p == ps[i],
        m < marked_pkts(path, t, sent, ps, took).len() - 1 ==> exists|j: int| i < j < took.len() && #[trigger] took[j],
    decreases took.len(),
{
    let us = took.drop_last();
    let n = took.len() - 1;
    let before = marked_pkts(path, t, sent, ps, us);
    if m < before.len() {
        let i = lemma_marked_before(path, t, sent, ps, us, m);
        assert(took[i] == us[i]);
        if m < before.len() - 1 {
            let j = choose|j: int| i < j < us.len() && #[trigger] us[j];
            assert(took[j]);
        } else if took[n] {
            assert(i < n);
        }
        i
    } else {
        n
    }
}

/// A datagram.
pub proof fn lemma_hs_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        hs_logged(o),
        o.v_phase_spec() is Open ==> rec_tied(o),
        n.v_phase_spec() is Closing ==> o.v_phase_spec() is Open || o.v_phase_spec() is Closing,
        took.len() == ps.len(),
        n.v_dgram_in(o, ps, took, e),
        conn_took_logged(o, n, path, len, now, ps, e, took),
        !(o.v_phase_spec() is Open) ==> n.rx_log == o.rx_log,
        shut_proved(o, n),
        n.live.complete == o.live.complete,
        o.live.complete ==> !o.v_live(PacketKind::Handshake),
    ensures
        hs_logged(n),
{
    reveal(hs_logged);
    reveal(conn_took_logged);
    let k = PacketKind::Handshake;
    lemma_unfold_v_dgram_in(n, o, ps, took, e);
    lemma_unfold_v_recv(o, k);
    lemma_unfold_v_recv(n, k);
    if n.v_phase_spec() is Closing {
        let m0 = o.rx_log.len() as int;
        assert forall|j: int| 0 <= j < n.rx_log.len() && (#[trigger] n.rx_log[j]).p.kind is Handshake implies n.spaces.recv_h.received_pns()
            != Set::<u64>::empty() || hs_valid(n) by {
            if !(o.v_phase_spec() is Open) {
                assert(n.rx_log[j] == o.rx_log[j]);
                let r = o.v_recv(k).received_pns();
                if r != Set::<u64>::empty() {
                    assert(exists|x: u64| r.contains(x)) by {
                        if forall|x: u64| !r.contains(x) {
                            assert(r =~= Set::<u64>::empty());
                        }
                    }
                    let x = choose|x: u64| r.contains(x);
                    assert(n.v_recv(k).received_pns().contains(x));
                }
            } else if j < m0 {
                assert(n.rx_log[j] == o.rx_log[j]);
                lemma_open_logged(o, j);
                assert(n.v_recv(k).received_pns().contains(o.rx_log[j].p.pn));
            } else {
                let i = lemma_marked_before(path, crate::rfc_conn::rx_time(o, now), o.out_log.len(), ps, took, j - m0);
                assert(took[i]);
                if j - m0 < n.rx_log.len() - m0 - 1 {
                    let i2 = choose|i2: int| i < i2 < took.len() && #[trigger] took[i2];
                    assert(took[i] && took[i2]);
                    assert(n.v_recv(ps[i].kind).received_pns().contains(ps[i].pn));
                } else {
                    // The last packet: the Initial space went with it, or had gone before.
                    assert(ps[i].kind is Handshake && o.v_live(ps[i].kind));
                    assert(!n.v_live(PacketKind::Initial)) by {
                        assert(crate::conn::took_hs(ps, took));
                    }
                }
            }
        }
    }
}

/// A close that §8.1 holds back, on the one path the connection has.
pub proof fn lemma_held_back(v: SpecConn, j: int)
    requires
        crate::api::conn::conn_inv(v),
        v.v_phase_spec() is Closing,
        v.v_budget_at(v.paths.paths.active_spec()) < u64::MAX,
        forall|p: PathId, q: PathId| #[trigger] v.paths.paths.has(p) && #[trigger] v.paths.paths.has(q) ==> p == q,
        0 <= j < v.rx_log.len(),
    ensures
        !(v.rx_log[j].p.kind is Handshake),
{
    reveal(hs_logged);
    lemma_unfold_v_budget_at(v, v.paths.paths.active_spec());
    v.paths.paths.lemma_wf();
    let q = v.hs.hs_path;
    assert(v.paths.paths.has(q));
    if v.rx_log[j].p.kind is Handshake {
        v.paths.paths.lemma_budget_valid(q);
    }
}

} // verus!

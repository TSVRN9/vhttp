//! RFC 9000 §8.1, §9: every Handshake packet processed came on the handshake's path, which the first one validated; and no step moves that
//! path. `conn_fed` carries it (`hs_fed`), so the layers above can say that the address a Handshake packet came from is validated.
use vstd::prelude::*;

use super::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use super::path_heard::tr;
#[cfg(verus_keep_ghost)]
use super::road::road_ok;
#[cfg(verus_keep_ghost)]
use crate::amp::validated_in;
use crate::datagram::{PathId, SpecPlain};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_took_logged, marked_pkts, rx_time};

verus! {

/// `l` has a Handshake packet.
pub open spec fn hs_in(l: Seq<RxPkt>) -> bool {
    exists|k: int| 0 <= k < l.len() && (#[trigger] l[k]).p.kind is Handshake
}

/// From `a` to `b`, if it is still open, the handshake's path stayed, and each Handshake packet logged came on it.
#[verifier::opaque]
pub open spec fn hs_fed(a: SpecConn, b: SpecConn) -> bool {
    b.v_phase_spec() is Open ==> {
        &&& b.hs.hs_path == a.hs.hs_path
        &&& forall|k: int| a.rx_log.len() <= k < b.rx_log.len() && (#[trigger] b.rx_log[k]).p.kind is Handshake ==> b.rx_log[k].path == b.hs.hs_path
    }
}

/// `hs_fed` refuses a Handshake packet of another path.
pub proof fn lemma_hs_rejects(a: SpecConn, b: SpecConn, k: int)
    requires
        b.v_phase_spec() is Open,
        a.rx_log.len() <= k < b.rx_log.len(),
        b.rx_log[k].p.kind is Handshake,
        b.rx_log[k].path != b.hs.hs_path,
    ensures
        !hs_fed(a, b),
{
    reveal(hs_fed);
}

/// Nothing logged.
pub proof fn lemma_hs_still(a: SpecConn, b: SpecConn)
    requires
        b.rx_log.len() == a.rx_log.len(),
        b.v_phase_spec() is Open ==> b.hs.hs_path == a.hs.hs_path,
    ensures
        hs_fed(a, b),
{
    reveal(hs_fed);
}

pub proof fn lemma_hs_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        hs_fed(a, b),
        hs_fed(b, c),
        c.v_phase_spec() is Open ==> b.v_phase_spec() is Open,
        b.rx_log.len() <= c.rx_log.len(),
        c.rx_log.take(b.rx_log.len() as int) == b.rx_log,
    ensures
        hs_fed(a, c),
{
    reveal(hs_fed);
    if c.v_phase_spec() is Open {
        assert forall|k: int| a.rx_log.len() <= k < c.rx_log.len() && (#[trigger] c.rx_log[k]).p.kind is Handshake implies c.rx_log[k].path == c.hs.hs_path by {
            if k < b.rx_log.len() {
                assert(c.rx_log.take(b.rx_log.len() as int)[k] == b.rx_log[k]);
            }
        }
    }
}

/// A packet logged is one that `took` marks.
proof fn lemma_marked_of(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, k: int) -> (i: int)
    requires
        0 <= k < marked_pkts(path, now, sent, ps, took).len(),
    ensures
        0 <= i < took.len(),
        took[i],
        marked_pkts(path, now, sent, ps, took)[k] == (RxPkt { path, now, sent, p: ps[i] }),
    decreases took.len(),
{
    let t = took.drop_last();
    if k < marked_pkts(path, now, sent, ps, t).len() {
        let i = lemma_marked_of(path, now, sent, ps, t, k);
        assert(took[i] == t[i]);
        i
    } else {
        took.len() - 1
    }
}

/// A datagram: the gate takes no Handshake packet of another path (`v_gate_spec`).
#[verifier::spinoff_prover]
pub proof fn lemma_hs_took(a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_took_logged(a, b, path, len, now, ps, err, took),
        b.hs.hs_path == a.hs.hs_path,
    ensures
        hs_fed(a, b),
{
    reveal(hs_fed);
    crate::rfc_conn::lemma_took_rx(a, b, path, len, now, ps, err, took);
    if b.v_phase_spec() is Open && a.v_phase_spec() is Open {
        reveal(conn_took_logged);
        let m = marked_pkts(path, rx_time(a, now), a.out_log.len(), ps, took);
        assert forall|k: int| a.rx_log.len() <= k < b.rx_log.len() && (#[trigger] b.rx_log[k]).p.kind is Handshake implies b.rx_log[k].path == b.hs.hs_path by {
            assert(b.rx_log[k] == m[k - a.rx_log.len()]);
            let i = lemma_marked_of(path, rx_time(a, now), a.out_log.len(), ps, took, k - a.rx_log.len());
            reveal(crate::conn::conn_marked);
            let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(a, path, len, v0)
                && #[trigger] crate::conn::marks_from(v0, path, len, ps, n, v, b, err, took) && crate::conn::err_new(a, b, len, ps, n, err, took);
            assert(i < n);
            crate::conn::lemma_marks_first_fit(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
            assert(took.take(n)[i] && ps.take(n)[i] == ps[i]);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Once an endpoint has successfully processed a Handshake packet from
//# the peer, it can consider the peer address to have been validated.
/// An open connection that processed a Handshake packet has the handshake's path validated.
pub proof fn lemma_hs_valid(v: SpecConn)
    requires
        crate::api::conn::conn_inv(v),
        v.v_phase_spec() is Open,
        hs_in(v.rx_log),
    ensures
        validated_in(tr(v.paths.paths, v.hs.hs_path)),
{
    let k = choose|k: int| 0 <= k < v.rx_log.len() && (#[trigger] v.rx_log[k]).p.kind is Handshake;
    assert(super::acks::got_tied(v)) by {
        reveal(crate::rfc_conn::conn_tied);
    }
    super::acks::lemma_got_at(v, k);
    super::conn_vocab::unfold::lemma_unfold_v_recv(v, PacketKind::Handshake);
    assert(v.spaces.recv_h.received_pns().contains(v.rx_log[k].p.pn));
    assert(road_ok(v));
    reveal(road_ok);
}

} // verus!

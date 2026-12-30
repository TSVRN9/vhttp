//! RFC 9000 §8.1: why a CONNECTION_CLOSE may wait until the closing period is over. What an address may be sent is limited only until it is
//! validated, and the first Handshake packet processed validates the handshake's. So of a closing connection whose close is held back on
//! that path (`lemma_held_back`), no packet it received but the last is a Handshake packet: the one that closed it, which is not
//! recorded (`hs_logged`, in `conn_inv`).
//!
//! And §9: the handshake's path is the one path a connection has until the handshake is complete (`one_path`).
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::{lemma_unfold_v_budget_at, lemma_unfold_v_dgram_in, lemma_unfold_v_live, lemma_unfold_v_phase_spec, lemma_unfold_v_recv};
#[cfg(verus_keep_ghost)]
use super::refusals::{got_pns, lemma_got_pns, rec_of, rec_tied};
#[cfg(verus_keep_ghost)]
use crate::api_spec::acks::rx_has;
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_took_logged, marked_pkts};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::conn::{keys_shown, took_hs};

verus! {

/// A CONNECTION_CLOSE went.
pub open spec fn has_close(l: Seq<SpecOutDatagram>) -> bool {
    exists|n: int, j: int, m: int| #![trigger l[n].packets[j].frames[m]]
        0 <= n < l.len() && 0 <= j < l[n].packets.len() && 0 <= m < l[n].packets[j].frames.len() && l[n].packets[j].frames[m] is ConnectionClose
}

/// One went in an Initial packet.
pub open spec fn initial_closed(l: Seq<SpecOutDatagram>) -> bool {
    exists|n: int, j: int, m: int| #![trigger l[n].packets[j].frames[m]]
        0 <= n < l.len() && 0 <= j < l[n].packets.len() && l[n].packets[j].kind is Initial && 0 <= m < l[n].packets[j].frames.len()
            && l[n].packets[j].frames[m] is ConnectionClose
}

/// One went in a Handshake packet.
pub open spec fn handshake_closed(l: Seq<SpecOutDatagram>) -> bool {
    exists|n: int, j: int, m: int| #![trigger l[n].packets[j].frames[m]]
        0 <= n < l.len() && 0 <= j < l[n].packets.len() && l[n].packets[j].kind is Handshake && 0 <= m < l[n].packets[j].frames.len()
            && l[n].packets[j].frames[m] is ConnectionClose
}

/// One went in a 1-RTT packet.
pub open spec fn onertt_closed(l: Seq<SpecOutDatagram>) -> bool {
    exists|n: int, j: int, m: int| #![trigger l[n].packets[j].frames[m]]
        0 <= n < l.len() && 0 <= j < l[n].packets.len() && l[n].packets[j].kind is OneRtt && 0 <= m < l[n].packets[j].frames.len()
            && l[n].packets[j].frames[m] is ConnectionClose
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
//# CONNECTION_CLOSE frames in a 1-RTT packet.
/// Once the handshake is complete a connection that sent a close sent it in a 1-RTT packet: the handshake is completed only while
/// the connection is open, and no close has gone then.
pub open spec fn close_done(v: SpecConn) -> bool {
    has_close(v.out_log) && v.live.complete ==> onertt_closed(v.out_log)
}

/// A Handshake packet came: one is among those received, the last of which may not be recorded.
pub open spec fn hs_came(v: SpecConn) -> bool {
    exists|j: int| 0 <= j < v.rx_log.len() && (#[trigger] v.rx_log[j]).p.kind is Handshake
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# A client will always know whether the server has Handshake keys
//# (see Section 17.2.2.1), but it is possible that a server does not
//# know whether the client has Handshake keys.  Under these
//# circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
//# both Handshake and Initial packets to ensure that at least one of
//# them is processable by the client.
/// A close went without one in an Initial packet only where that space was done with: the handshake complete, or a Handshake packet come.
pub open spec fn close_first(v: SpecConn) -> bool {
    has_close(v.out_log) ==> initial_closed(v.out_log) || v.live.complete || hs_came(v)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# *  Prior to confirming the handshake, a peer might be unable to
//#    process 1-RTT packets, so an endpoint SHOULD send a
//#    CONNECTION_CLOSE frame in both Handshake and 1-RTT packets.
/// Once a close went the connection is open no more, and one went in a Handshake packet unless the handshake was complete, or TLS
/// had written no Handshake flight (`keys_shown`) and no Handshake packet had gone, which then stays so (`lemma_hs_kept`).
pub open spec fn close_hs(v: SpecConn) -> bool {
    has_close(v.out_log) ==> !(v.v_phase_spec() is Open) && (handshake_closed(v.out_log) || v.live.complete || !keys_shown(v)
        && !handshake_sent(v.out_log))
}

/// A Handshake packet went.
pub open spec fn handshake_sent(l: Seq<SpecOutDatagram>) -> bool {
    exists|n: int, j: int| #![trigger l[n].packets[j]] 0 <= n < l.len() && 0 <= j < l[n].packets.len() && l[n].packets[j].kind is Handshake
}

/// Once a Handshake packet went, there were keys for it: TLS had written its flight, or the Initial space was done with.
pub open spec fn hs_sent(v: SpecConn) -> bool {
    handshake_sent(v.out_log) ==> keys_shown(v) || !v.live.live_i
}

/// Of a closing connection: if a packet it received before the last is a Handshake packet, one is recorded; and if any is, the last
/// one too, the handshake's path is validated (RFC 9000 §8.1). Its Initial space ended only as `close_first` says. And of every one,
/// `close_first`.
#[verifier::opaque]
pub open spec fn hs_logged(v: SpecConn) -> bool {
    &&& close_first(v)
    &&& close_hs(v)
    &&& close_done(v)
    &&& hs_sent(v)
    &&& v.v_phase_spec() is Closing && !v.live.complete && !v.live.live_i ==> hs_came(v)
    &&& v.v_phase_spec() is Closing ==> {
        &&& forall|j: int|
            0 <= j < v.rx_log.len() - 1 && (#[trigger] v.rx_log[j]).p.kind is Handshake ==> v.spaces.recv_h.received_pns()
                != Set::<u64>::empty()
        &&& forall|j: int|
            0 <= j < v.rx_log.len() && (#[trigger] v.rx_log[j]).p.kind is Handshake ==> v.paths.paths.state_spec(v.hs.hs_path)
                is Validated
    }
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
        crate::api_spec::crypto_log::spaces_kept(o),
        o.live.complete ==> n.live.complete,
        o.rx_log.is_prefix_of(n.rx_log),
        n.v_phase_spec() is Closing && !n.live.complete ==> (o.live.live_i ==> n.live.live_i),
        initial_closed(o.out_log) ==> initial_closed(n.out_log),
        has_close(n.out_log) ==> has_close(o.out_log) || initial_closed(n.out_log) || o.live.complete || o.v_phase_spec() is Closing
            && !o.live.live_i,
        // a connection that is open no more stays so, and its Handshake keys show no more
        !(o.v_phase_spec() is Open) ==> !(n.v_phase_spec() is Open) && (keys_shown(n) ==> keys_shown(o)),
        keys_shown(o) ==> keys_shown(n),
        !o.live.live_i ==> !n.live.live_i,
        handshake_sent(n.out_log) ==> handshake_sent(o.out_log) || keys_shown(o) || !o.live.live_i,
        !(o.v_phase_spec() is Open) && handshake_sent(n.out_log) ==> handshake_sent(o.out_log) || handshake_closed(n.out_log),
        handshake_closed(o.out_log) ==> handshake_closed(n.out_log),
        has_close(n.out_log) ==> has_close(o.out_log) || !(o.v_phase_spec() is Open) && !(n.v_phase_spec() is Open) && (handshake_closed(
            n.out_log) || o.live.complete || !keys_shown(o) && !handshake_sent(n.out_log)),
        !(o.v_phase_spec() is Open) ==> (n.live.complete ==> o.live.complete),
        onertt_closed(o.out_log) ==> onertt_closed(n.out_log),
        has_close(n.out_log) && !has_close(o.out_log) && n.live.complete ==> onertt_closed(n.out_log),
        n.v_phase_spec() is Closing ==> crate::api_spec::crypto_log::hs_proved(n),
        n.v_phase_spec() is Closing && o.v_phase_spec() is Closing && o.paths.paths.state_spec(o.hs.hs_path) is Validated
            ==> n.paths.paths.state_spec(n.hs.hs_path) is Validated,
        n.v_phase_spec() is Closing ==> {
            &&& o.v_phase_spec() is Open || o.v_phase_spec() is Closing
            &&& n.rx_log == o.rx_log
            &&& n.spaces.recv_h.received_pns() == o.spaces.recv_h.received_pns()
        },
    ensures
        hs_logged(n),
{
    reveal(hs_logged);
    lemma_came_on(o, n);
    if n.v_phase_spec() is Closing && !n.live.complete && !n.live.live_i {
        lemma_unfold_v_phase_spec(o);
        if o.v_phase_spec() is Open && !o.live.live_i {
            lemma_recorded_came(o);
        }
        assert(hs_came(o));
    }
    if n.v_phase_spec() is Closing && o.v_phase_spec() is Open {
        assert forall|j: int| 0 <= j < n.rx_log.len() - 1 && (#[trigger] n.rx_log[j]).p.kind is Handshake implies n.spaces.recv_h.received_pns()
            != Set::<u64>::empty() by {
            assert(o.rx_log[j] == n.rx_log[j]);
            lemma_open_logged(o, j);
            lemma_unfold_v_recv(o, PacketKind::Handshake);
        }
        assert forall|j: int| 0 <= j < n.rx_log.len() && (#[trigger] n.rx_log[j]).p.kind is Handshake implies n.paths.paths.state_spec(
            n.hs.hs_path,
        ) is Validated by {
            assert(o.rx_log[j] == n.rx_log[j]);
            lemma_open_logged(o, j);
            lemma_unfold_v_recv(o, PacketKind::Handshake);
            assert(o.spaces.recv_h.received_pns().contains(o.rx_log[j].p.pn));
        }
    }
}

/// A Handshake packet that came stays so.
proof fn lemma_came_on(o: SpecConn, n: SpecConn)
    requires
        o.rx_log.is_prefix_of(n.rx_log),
    ensures
        hs_came(o) ==> hs_came(n),
{
    if hs_came(o) {
        let j = choose|j: int| 0 <= j < o.rx_log.len() && (#[trigger] o.rx_log[j]).p.kind is Handshake;
        assert(n.rx_log[j] == o.rx_log[j]);
    }
}

/// An open one that records a Handshake packet received one.
proof fn lemma_recorded_came(v: SpecConn)
    requires
        rec_tied(v),
        v.spaces.recv_h.received_pns() != Set::<u64>::empty(),
    ensures
        hs_came(v),
{
    reveal(rec_tied);
    let k = PacketKind::Handshake;
    let r = v.spaces.recv_h.received_pns();
    assert(exists|x: u64| r.contains(x)) by {
        if forall|x: u64| !r.contains(x) {
            assert(r =~= Set::<u64>::empty());
        }
    }
    let x = choose|x: u64| r.contains(x);
    lemma_unfold_v_recv(v, k);
    assert(rec_of(v.v_recv(k), v.rx_log, v.out_log, k));
    lemma_got_pns(v.rx_log, k, x);
    assert(rx_has(v.rx_log, k, x));
}

/// A packet that `took` marks is among the marked.
proof fn lemma_marked_has(path: PathId, t: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> (m: int)
    requires
        0 <= i < took.len(),
        took[i],
    ensures
        0 <= m < marked_pkts(path, t, sent, ps, took).len(),
        marked_pkts(path, t, sent, ps, took)[m].p == ps[i],
    decreases took.len(),
{
    let us = took.drop_last();
    if i < took.len() - 1 {
        assert(us[i] == took[i]);
        lemma_marked_has(path, t, sent, ps, us, i)
    } else {
        marked_pkts(path, t, sent, ps, took).len() - 1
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
        crate::api_spec::crypto_log::spaces_kept(o),
        o.live.complete ==> n.live.complete,
        n.out_log == o.out_log,
        !(o.v_phase_spec() is Open) ==> !(n.v_phase_spec() is Open) && (keys_shown(n) ==> keys_shown(o)),
        keys_shown(o) ==> keys_shown(n),
        !o.live.live_i ==> !n.live.live_i,
        !(o.v_phase_spec() is Open) ==> (n.live.complete ==> o.live.complete),
        n.v_phase_spec() is Closing ==> crate::api_spec::crypto_log::hs_proved(n),
        n.v_phase_spec() is Closing && o.v_phase_spec() is Closing && o.paths.paths.state_spec(o.hs.hs_path) is Validated
            ==> n.paths.paths.state_spec(n.hs.hs_path) is Validated,
    ensures
        hs_logged(n),
{
    reveal(hs_logged);
    reveal(conn_took_logged);
    let k = PacketKind::Handshake;
    lemma_unfold_v_dgram_in(n, o, ps, took, e);
    lemma_unfold_v_recv(o, k);
    lemma_unfold_v_recv(n, k);
    lemma_came_on(o, n);
    if n.v_phase_spec() is Closing && !n.live.complete && !n.live.live_i {
        lemma_unfold_v_live(n, PacketKind::Initial);
        lemma_unfold_v_live(o, PacketKind::Initial);
        if took_hs(ps, took) {
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake;
            let m = lemma_marked_has(path, crate::rfc_conn::rx_time(o, now), o.out_log.len(), ps, took, i);
            assert(n.rx_log[o.rx_log.len() + m].p == ps[i]);
        } else {
            lemma_unfold_v_phase_spec(o);
            assert(!o.live.live_i);
            if o.v_phase_spec() is Open {
                lemma_recorded_came(o);
            }
            assert(hs_came(o));
        }
    }
    if n.v_phase_spec() is Closing {
        let m0 = o.rx_log.len() as int;
        assert forall|j: int| 0 <= j < n.rx_log.len() - 1 && (#[trigger] n.rx_log[j]).p.kind is Handshake implies n.spaces.recv_h.received_pns()
            != Set::<u64>::empty() by {
            if !(o.v_phase_spec() is Open) {
                let r = o.v_recv(k).received_pns();
                assert(r != Set::<u64>::empty());
                assert(exists|x: u64| r.contains(x)) by {
                    if forall|x: u64| !r.contains(x) {
                        assert(r =~= Set::<u64>::empty());
                    }
                }
                let x = choose|x: u64| r.contains(x);
                assert(n.v_recv(k).received_pns().contains(x));
            } else if j < m0 {
                assert(n.rx_log[j] == o.rx_log[j]);
                lemma_open_logged(o, j);
                assert(n.v_recv(k).received_pns().contains(o.rx_log[j].p.pn));
            } else {
                let i = lemma_marked_before(path, crate::rfc_conn::rx_time(o, now), o.out_log.len(), ps, took, j - m0);
                let i2 = choose|i2: int| i < i2 < took.len() && #[trigger] took[i2];
                assert(took[i] && took[i2]);
                assert(n.v_recv(ps[i].kind).received_pns().contains(ps[i].pn));
            }
        }
        assert forall|j: int| 0 <= j < n.rx_log.len() && (#[trigger] n.rx_log[j]).p.kind is Handshake implies n.paths.paths.state_spec(
            n.hs.hs_path,
        ) is Validated by {
            if !(o.v_phase_spec() is Open) {
                assert(o.rx_log[j] == n.rx_log[j]);
                assert(o.paths.paths.state_spec(o.hs.hs_path) is Validated);
            } else if j < m0 {
                assert(n.rx_log[j] == o.rx_log[j]);
                lemma_open_logged(o, j);
                assert(n.v_recv(k).received_pns().contains(o.rx_log[j].p.pn));
            } else {
                let i = lemma_marked_before(path, crate::rfc_conn::rx_time(o, now), o.out_log.len(), ps, took, j - m0);
                assert(took[i] && ps[i].kind is Handshake);
                assert(took_hs(ps, took));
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

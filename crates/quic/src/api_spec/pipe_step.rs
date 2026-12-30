//! The pipeline's relations over `SpecConn` (quic::pipeline, spike S8): a received datagram opened against the
//! connection's receive keys and largest packet numbers, handed to `on_datagram`, its reset tail to
//! `on_reset_candidate`; the 1-RTT refeed once the handshake completes; the accepting datagram. Each is the
//! composition of `conn_step_*` (conn_step.rs), opaque, revealed only where a caller assembles or takes it apart
//! (S8 finding 4). `H3ServerApi`'s and `QuicServerApi`'s relations compose them.
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::SpecConn;
#[allow(unused_imports)]
use super::conn_vocab::*;
use super::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use super::p4d_pipe::{accept_failed, pipe_receive_rx};
use super::passes::*;
use crate::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
use crate::cid::LOCAL_CID_LEN;
use crate::datagram::{PathId, SpecPlain};
use crate::codes::{MAX_CID_LEN, MIN_INITIAL_DATAGRAM};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::handshake::local_tp_ok;
use crate::header::{LongType, SpecHeader};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::header::{rfc_header, rfc_long_header};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::pipeline::rx_keys;
use crate::protect::SpecRx;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::protect::rfc_open_datagram;
#[cfg(verus_keep_ghost)]
use super::p4d_pipe::rfc_unprotect_kp;
use crate::tp::TransportParams;

verus! {

/// The largest packet number received per space, as `pipeline::open_for` reads them.
pub open spec fn largest3(c: SpecConn) -> Seq<Option<u64>> {
    seq![
        c.v_recv(PacketKind::Initial).largest_spec(),
        c.v_recv(PacketKind::Handshake).largest_spec(),
        c.v_recv(PacketKind::OneRtt).largest_spec(),
    ]
}

/// `m` is the highest number in `s`.
pub open spec fn is_top(s: Set<u64>, m: Option<u64>) -> bool {
    match m {
        Some(l) => s.contains(l) && forall|p: u64| #[trigger] s.contains(p) ==> p <= l,
        None => s == Set::<u64>::empty(),
    }
}

/// What packet numbers are decoded against (RFC 9000 A.3): the highest number processed in the space, while
/// the connection is open.
#[verifier::opaque]
pub open spec fn largest_ok(c: SpecConn) -> bool {
    forall|k: PacketKind| c.v_phase_spec() is Open && #[trigger] c.v_live(k) ==> is_top(c.v_recv(k).received_pns(), c.v_recv(k).largest_spec())
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# In the closing state, an endpoint retains only enough information to
//# generate a packet containing a CONNECTION_CLOSE frame and to identify
//# packets as belonging to the connection.
/// Whether 1-RTT packets are opened: once the handshake is complete (RFC 9001 §5.7), and while the connection is open. One that is over
/// processes no packet, so it opens none, and no packet moves its key phase (RFC 9001 §6).
pub open spec fn opens_1rtt(c: SpecConn) -> bool {
    c.v_live(PacketKind::OneRtt) && c.v_phase_spec() is Open
}

/// `pipeline::open_for`: the datagram opened with the 1-RTT keys gated on `opens_1rtt`.
pub open spec fn rx_of(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, d: Seq<u8>) -> SpecRx {
    rfc_open_datagram(d, rx_keys(keys, opens_1rtt(c)), largest3(c))
}

/// What the passes over the datagram `d` that found the connection as `c0` read (`super::passes`): the keys `rx_of` opens with, the packet
/// numbers and the probe timeout as they were then. `nn` is read only with a key phase.
pub open spec fn pass_cx(c0: SpecConn, keys: Seq<Option<SpecKeyPair>>, nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>) -> PassCx {
    PassCx { d, path, keys: rx_keys(keys, opens_1rtt(c0)), largest: largest3(c0), nn, now, pto: c0.v_pto_spec(), rand }
}

/// `pipeline::receive`'s middle states: `m` after `on_datagram`'s pass over the packets of the datagram up to the first in error, `c1` after the passes over
/// those behind it, before the reset tail. `kp` and `f` are the key phase and the failures after the first walk, `kp1` and `f1` after the last pass.
pub open spec fn pipe_mid(
    w: PassCx,
    c0: SpecConn,
    rx: SpecRx,
    kp: Option<SpecKeyPhase>,
    f: nat,
    m: SpecConn,
    c1: SpecConn,
    c2: SpecConn,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
) -> bool {
    &&& conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
    &&& conn_inv(m)
    &&& passes(w, m, rx.end, kp, f, c1, kp1, f1)
    &&& conn_inv(c1)
    &&& match rx.reset_tail {
        Some(t) => conn_step_on_reset_candidate(c1, c2, t, w.now) && conn_reset_at(c1, c2, t, w.path),
        None => c2 == c1,
    }
}

/// `pipeline::receive(c, d, path, now, rand, keys)`: every packet of the opened datagram to `on_datagram` (counted
/// on its path even with none, RFC 9000 §8.1), those behind one in error by a pass each (§12.2), then a reset tail to
/// `on_reset_candidate` (§10.3.1). No datagram has as many packets as the integrity limit has failures, so they count from 0 here.
#[verifier::opaque]
pub open spec fn pipe_receive_step(
    c0: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    c2: SpecConn,
) -> bool {
    exists|nn: SpecKeyPair, kp1: Option<SpecKeyPhase>, f1: nat| #[trigger] pipe_receive_rx(pass_cx(c0, keys, nn, d, path, now, rand), c0, rx_of(c0, keys, d), None, 0, c2, kp1, f1)
}

pub open spec fn header_dcid(h: SpecHeader) -> Seq<u8> {
    match h {
        SpecHeader::Long { dcid, .. } => dcid,
        SpecHeader::Short { dcid, .. } => dcid,
        SpecHeader::UnsupportedVersion { dcid, .. } => dcid,
    }
}

/// `pipeline::all_to`: every packet of `rx`, and its error's header, has Destination Connection ID `dcid`.
pub open spec fn all_to_spec(rx: SpecRx, dcid: Seq<u8>) -> bool {
    &&& forall|i: int| 0 <= i < rx.packets.len() ==> (#[trigger] rx.packets[i]).dcid == dcid
    &&& rx.error matches Some((_, h)) ==> h.dcid == dcid
}

/// The bytes a second reading of the datagram `d` counts on `path` (RFC 9000 §8.1): none if the path is held, whose first reading
/// counted them, else all, which no reading counted yet: the path may begin with a packet that only opens now. (No slice is longer than
/// `usize` holds.)
#[verifier::opaque]
pub open spec fn again_len(c: SpecConn, path: PathId, d: Seq<u8>) -> usize {
    if c.v_has_path(path) || d.len() > usize::MAX {
        0
    } else {
        d.len() as usize
    }
}

pub proof fn lemma_again_len(c: SpecConn, path: PathId, d: Seq<u8>)
    ensures
        again_len(c, path, d) == 0 || again_len(c, path, d) == d.len(),
        d.len() <= usize::MAX && !c.v_has_path(path) ==> again_len(c, path, d) == d.len(),
        c.v_has_path(path) ==> again_len(c, path, d) == 0,
{
    reveal(again_len);
}

/// `pipeline::refeed_one_rtt(c, d, path, now, rand, keys)`: only an open, complete connection is refed; only the
/// 1-RTT packet can open; it is processed only if it, and any error, has the first header's DCID (RFC 9000 §12.2); the
/// datagram counts `again_len` bytes.
#[verifier::opaque]
pub open spec fn refeed_step(
    c: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecConn,
) -> bool {
    if !c.v_live(PacketKind::OneRtt) || !(c.v_phase_spec() is Open) {
        n == c
    } else {
        match rfc_header(d, LOCAL_CID_LEN as nat) {
            None => n == c,
            Some(h) => {
                let rx = rx_of(c, seq![None, None, keys[2]], d);
                if all_to_spec(rx, header_dcid(h)) {
                    conn_step_on_datagram(c, n, path, again_len(c, path, d), rx.packets, rx.error, now, rand)
                } else {
                    n == c
                }
            },
        }
    }
}

/// `pipeline::accept_datagram(d, path, now, rand, local_tp, keys)`: a client Initial whose first packet (or error
/// header) carries the first header's DCID, accepted by `Connection::accept`, then the whole datagram to
/// `on_datagram`, and the packets behind one in error by a pass each. `c0` is the accepted connection before its first datagram, `f` the number of
/// packets that failed authentication (RFC 9001 §6.6 counts them: they are the connection's).
pub open spec fn accept_mid(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    local_tp: TransportParams,
    keys: Seq<Option<SpecKeyPair>>,
    c0: SpecConn,
    c: SpecConn,
    f: nat,
) -> bool {
    let rx = rfc_open_datagram(d, rx_keys(keys, false), seq![None, None, None]);
    let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    &&& rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && p.dcid == dcid
    &&& rx.packets.len() > 0 || rx.error is Some
    &&& conn_step_accept(p, d.len() as usize, path, now, rand, local_tp, Some(c0))
    // N9 (SCT-R10): the accepted connection's CID state (`ConnApi::accept`).
    &&& crate::conn::conn_accept_cids(p, rand, c0)
    &&& c0.v_phase_spec() is Open
    // `nn` is read only with a key phase, and there is none here (`lemma_passes_none`).
    &&& exists|m: SpecConn, k: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
        && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, keys, nn), m, rx.end, None, accept_failed(d, keys), c, k, f)
    &&& conn_inv(c)
}

/// `pass_cx` of the accepting datagram: the Initial keys only, nothing received before; no key phase, so its inputs are not read.
pub open spec fn accept_cx(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, nn: SpecKeyPair) -> PassCx {
    PassCx { d, path, keys: rx_keys(keys, false), largest: seq![None, None, None], nn, now, pto: 0, rand }
}

/// The connection `c` that `accept_datagram` returned, and the packets that failed authentication by then.
#[verifier::opaque]
pub open spec fn accept_counted(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    local_tp: TransportParams,
    keys: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
    f: nat,
) -> bool {
    exists|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, local_tp, keys, c0, c, f)
}

/// The first walk counts a failure for no more than each byte it walked.
proof fn lemma_accept_failed_walked(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, gk: Seq<Option<SpecKeyPair>>, none: Seq<Option<u64>>)
    requires
        keys.len() == 3,
        gk == rx_keys(keys, false),
        none == seq![None::<u64>, None, None],
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        accept_failed(d, keys) <= rfc_open_datagram(d, gk, none).end <= d.len(),
{
    hide(crate::api_spec::p4d_pipe::rfc_open_datagram_kp);
    hide(rfc_open_datagram);
    hide(rx_keys);
    reveal(accept_failed);
    lemma_walk_counted(d, gk, none, keys[0]->Some_0);
}

/// The same of the walk itself, with no key phase.
proof fn lemma_walk_counted(d: Seq<u8>, gk: Seq<Option<SpecKeyPair>>, none: Seq<Option<u64>>, nn: SpecKeyPair)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        crate::api_spec::p4d_pipe::rfc_open_datagram_kp(d, gk, None, 0, none, nn, 0, 0).2 <= rfc_open_datagram(d, gk, none).end <= d.len(),
{
    hide(crate::api_spec::p4d_pipe::rfc_open_datagram_kp);
    hide(rfc_open_datagram);
    crate::api_spec::p4d_pipe::lemma_walk_failed_bound(d, gk, none, nn, 0, 0);
    crate::api_spec::p4d_pipe::lemma_open_datagram_kp_none(d, gk, 0, none, nn, 0, 0);
}

/// A datagram counts no more failures than it has bytes.
pub proof fn lemma_accept_counted_le(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, keys: Seq<Option<SpecKeyPair>>, c: SpecConn, f: nat)
    requires
        accept_counted(d, path, now, rand, tp, keys, c, f),
        keys.len() == 3,
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        f <= d.len(),
{
    hide(passes);
    hide(conn_step_accept);
    hide(conn_step_on_datagram);
    hide(rfc_open_datagram);
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, keys, c0, c, f);
    let rx = rfc_open_datagram(d, rx_keys(keys, false), seq![None, None, None]);
    let (m, k, nn) = choose|m: SpecConn, k: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
        && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, keys, nn), m, rx.end, None, accept_failed(d, keys), c, k, f);
    let gk = rx_keys(keys, false);
    let none = seq![None::<u64>, None, None];
    lemma_accept_failed_walked(d, keys, gk, none);
    crate::api_spec::passes::lemma_passes_failed(accept_cx(d, path, now, rand, keys, nn), m, rx.end, None, accept_failed(d, keys), c, k, f);
}

/// The packet a connection was accepted for passes its gate: the connection takes it, or closes for it.
pub proof fn lemma_first_passes(first: SpecPlain, len: usize, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, c: SpecConn)
    requires
        conn_step_accept(first, len, path, now, rand, tp, Some(c)),
        crate::datagram::plain_wf(first),
    ensures
        c.v_phase_spec() is Open,
        c.v_has_path(path),
        c.v_gate_spec(path, len, first),
{
    unfold::lemma_unfold_v_has_path(c, path);
    unfold::lemma_unfold_v_gate_spec(c, path, len, first);
    unfold::lemma_unfold_v_recv(c, PacketKind::Initial);
    unfold::lemma_unfold_v_client_scid_spec(c);
    unfold::lemma_unfold_v_odcid_spec(c);
    lemma_no_challenge(first.frames);
}

/// RFC 9000 §12.4: an Initial packet has no PATH_CHALLENGE frame.
pub proof fn lemma_no_challenge(fs: Seq<crate::frame::SpecFrame>)
    requires
        crate::payload::frames_received(fs, PacketKind::Initial),
    ensures
        v_count_ch(fs) == 0,
    decreases fs.len(),
{
    unfold::lemma_unfold_v_count_ch(fs);
    if fs.len() > 0 {
        let t = fs.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies t[i] == fs[i] by {}
        assert(crate::payload::frames_received(t, PacketKind::Initial)) by {
            assert forall|i: int| 0 <= i < t.len() implies crate::frame::frame_wf(#[trigger] t[i]) && crate::payload::frame_permitted(
                crate::frame::spec_frame_type(t[i]), PacketKind::Initial) by {
                assert(t[i] == fs[i]);
            }
            assert forall|i: int| 0 <= i < t.len() implies !(#[trigger] t[i] is HandshakeDone) && !(t[i] is Padding) by {
                assert(t[i] == fs[i]);
            }
        }
        lemma_no_challenge(t);
        assert(crate::payload::frame_permitted(crate::frame::spec_frame_type(fs[fs.len() - 1]), PacketKind::Initial));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
//# A server MUST discard an Initial packet that is carried in a UDP
//# datagram with a payload that is smaller than the smallest allowed
//# maximum datagram size of 1200 bytes.
/// The only reasons a client's datagram `d` makes no connection under `keys`: it does not start with an Initial; it is longer
/// than a UDP payload or shorter than 1200 bytes; no packet of it opens; the first that does is not an Initial, is for another
/// connection ID than the first header's, or has connection IDs of a length RFC 9000 forbids (§7.2, §17.2); or our own
/// transport parameters `tp` are not ones we can run (`local_tp_ok`).
#[verifier::opaque]
pub open spec fn allowed_accept_err(d: Seq<u8>, tp: TransportParams, keys: Seq<Option<SpecKeyPair>>) -> bool {
    let rx = rfc_open_datagram(d, rx_keys(keys, false), seq![None, None, None]);  // rfc-quantity: seq!: the largest packet number received in each space, none before the first datagram (RFC 9000 §17.1)
    let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    ||| !(rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, .. }))
    ||| d.len() > MAX_UDP_PAYLOAD || d.len() < MIN_INITIAL_DATAGRAM
    ||| rx.packets.len() == 0 && rx.error is None
    ||| !(p.kind is Initial)
    ||| rfc_long_header(d) matches Some(SpecHeader::Long { dcid, .. }) && p.dcid != dcid
    ||| p.dcid.len() < 8 || p.dcid.len() > MAX_CID_LEN || p.scid.len() > MAX_CID_LEN
    ||| !local_tp_ok(tp@)
}

/// Non-vacuity: a datagram of 1200 bytes whose one packet opens as an Initial for its header's 8-byte connection ID is not
/// refused; one byte less is.
pub proof fn lemma_allowed_accept_err_rejects(d: Seq<u8>, tp: TransportParams, keys: Seq<Option<SpecKeyPair>>)
    ensures
        ({
            let rx = rfc_open_datagram(d, rx_keys(keys, false), seq![None, None, None]);
            d.len() == 1200 && rx.packets.len() > 0 && rx.packets[0].kind is Initial && rx.packets[0].dcid.len() == 8
                && rx.packets[0].scid.len() == 0 && local_tp_ok(tp@) && (rfc_long_header(d) matches Some(
                SpecHeader::Long { ty: LongType::Initial, dcid, .. },
            ) && dcid == rx.packets[0].dcid)
        }) ==> !allowed_accept_err(d, tp, keys),
        d.len() == 1199 ==> allowed_accept_err(d, tp, keys),
{
    hide(rfc_open_datagram);
    hide(rfc_long_header);
    reveal(allowed_accept_err);
}

/// What a datagram that begins with the Initial `p`, which opens (`lemma_unprotect_first`), leaves of them: none, if it is long enough and its
/// connection ID too.
pub proof fn lemma_accept_first(d: Seq<u8>, tp: TransportParams, keys: Seq<Option<SpecKeyPair>>, p: SpecPlain)
    requires
        MIN_INITIAL_DATAGRAM <= d.len() <= MAX_UDP_PAYLOAD,
        local_tp_ok(tp@),
        keys.len() == 3 && keys[2] is None,
        rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && dcid == p.dcid,
        rfc_open_datagram(d, keys, seq![None, None, None]).packets.len() > 0,
        rfc_open_datagram(d, keys, seq![None, None, None]).packets[0] == p,
        p.kind is Initial && 8 <= p.dcid.len() <= MAX_CID_LEN && p.scid.len() <= MAX_CID_LEN,
    ensures
        !allowed_accept_err(d, tp, keys),
{
    hide(rfc_open_datagram);
    hide(rfc_long_header);
    assert(rx_keys(keys, false) =~= keys);
    reveal(allowed_accept_err);
}

/// What `accept_datagram` returned: no connection, for one of `allowed_accept_err`'s reasons, or one reached by `accept_mid` (`accept_counted`).
#[verifier::opaque]
pub open spec fn accept_datagram_step(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    local_tp: TransportParams,
    keys: Seq<Option<SpecKeyPair>>,
    r: Option<SpecConn>,
) -> bool {
    match r {
        Some(c) => exists|f: nat| #[trigger] accept_counted(d, path, now, rand, local_tp, keys, c, f),
        None => allowed_accept_err(d, local_tp, keys),
    }
}

/// What opens a connection (catalog C10): `accept_datagram` makes one only for a datagram of 1200 bytes or more whose
/// first packet opens as an Initial for the connection ID, of 8 to 20 bytes, of its long header.
pub proof fn lemma_accept_opened(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
)
    requires
        accept_datagram_step(d, path, now, rand, tp, keys, Some(c)),
        keys.len() == 3 && keys[2] is None,
    ensures
        ({
            let rx = rfc_open_datagram(d, keys, seq![None, None, None]);
            let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
            &&& d.len() as usize >= MIN_INITIAL_DATAGRAM
            &&& rx.packets.len() > 0 || rx.error is Some
            &&& p.kind is Initial && 8 <= p.dcid.len() <= MAX_CID_LEN
            &&& rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && p.dcid == dcid
        }),
{
    hide(rfc_open_datagram);
    hide(rfc_long_header);
    hide(conn_step_on_datagram);
    hide(crate::conn::conn_accept_cids);
    assert(rx_keys(keys, false) =~= keys);
    reveal(accept_datagram_step);
    let f = choose|f: nat| #[trigger] accept_counted(d, path, now, rand, tp, keys, c, f);
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, keys, c0, c, f);
}

} // verus!

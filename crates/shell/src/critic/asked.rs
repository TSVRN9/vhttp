//! MUSTs a server can break that the statement never asked (docs/areas, redteam4). `*_rejects`: now asked. The others
//! are open rows (`rt4-*` in docs/carryovers.tsv), each with a lemma that the statement still accepts the breach.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::protect_ok;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//# UDP datagrams MUST NOT be fragmented at the IP layer.
/// RT4-1 (fixed): a server that asked for no DF bit, or was refused one and served all the same.
pub proof fn lemma_fragmenting_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        h.len() < 2 || h[1] != (Ev::DfRequested { ok: true }),
    ensures
        !master(h, cfg, ls, r),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// RT4-2 (fixed): the request was answered, the client's STOP_SENDING says H3_REQUEST_REJECTED, and a reset that copies it
/// (a client reads "not processed, send it again") is refused.
pub proof fn lemma_rejected_after_reply_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, fs: u64)
    requires
        was_replied(a, id),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: h3::codes::H3_REQUEST_REJECTED, final_size: fs }),
{
}

/// The near case is accepted: the same reset with H3_REQUEST_CANCELLED.
pub proof fn lemma_rejected_stop_cancelled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, fs: u64)
    requires
        id % 4 == 0 && fs == high(s, id) && !all_through(h, a, id),
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is ResetStream),
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id: id, error_code: h3::codes::H3_REQUEST_REJECTED }) > 0,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: h3::codes::H3_REQUEST_CANCELLED, final_size: fs }),
{
}

/// `p` with the other spin bit.
pub open spec fn spun(p: SpecOutPacket) -> SpecOutPacket {
    SpecOutPacket { spin: !p.spin, ..p }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
//# Even when the spin bit is not disabled by the administrator, endpoints
//# MUST disable their use of the spin bit for a random selection of at
//# least one in every 16 network paths, or for one in every 16 connection
//# IDs, in order to ensure that QUIC connections that disable the spin
//# bit are commonly observed on the network.
/// RT4-3 (open, `rt4-spin-free`): `packet_allowed` reads a packet's kind, numbers, IDs and frames, and `protect_ok` and
/// `gen_ok` of it: none of them moves with the spin bit, so the bit may follow the client's on every path.
pub proof fn lemma_any_spin(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecOutPacket, g: nat)
    ensures
        spun(p).spin != p.spin,
        spun(p).kind == p.kind && spun(p).pn == p.pn && spun(p).pn_len == p.pn_len && spun(p).frames == p.frames,
        spun(p).dcid == p.dcid && spun(p).scid == p.scid,
        protect_ok(spun(p)) == protect_ok(p),
        gen_ok(h, cfg, l, a, spun(p), g) == gen_ok(h, cfg, l, a, p, g),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// RT4-4 (fixed in the statement): a PING sent to a path found to carry no 1200 bytes is refused.
pub proof fn lemma_small_path_ping_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        found_small(h, cfg, l, a, ev_peer(h[at])),
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && ps[j].frames[i] == SpecFrame::Ping,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(!spares_small(ps, ev_data(h[at]).len()));
}

/// The near cases are spared: a datagram of CONNECTION_CLOSE, of any size, and a probe of 1200 bytes with a PATH_CHALLENGE.
pub proof fn lemma_small_path_spared(p: SpecOutPacket, c: SpecFrame, d: [u8; 8], len: nat)
    requires
        c is ConnectionClose,
    ensures
        spares_small(seq![SpecOutPacket { frames: seq![c], ..p }], len),
        spares_small(seq![SpecOutPacket { frames: seq![SpecFrame::PathChallenge(d@)], ..p }], 1200),
        !spares_small(seq![SpecOutPacket { frames: seq![SpecFrame::PathChallenge(d@)], ..p }], 1199),
{
    let q = seq![SpecOutPacket { frames: seq![SpecFrame::PathChallenge(d@)], ..p }];
    assert(q[0].frames[0] is PathChallenge);
}

/// RT4-5 (open, `rt4-turns-free`): `cost_ok` bounds each turn and not their number, so a server that takes turn upon turn
/// that does nothing is within it.
pub proof fn lemma_idle_turns(h: Seq<Ev>, r: Res)
    requires
        r.steps == Seq::new(clocks(h).len(), |i: int| 0nat),
    ensures
        cost_ok(h, r),
{
}

} // verus!

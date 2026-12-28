//! MUSTs a server can break that the statement never asked (docs/areas, redteam4). `*_rejects`: now asked. The others
//! are open rows in docs/carryovers.tsv, each with a lemma that the statement still accepts the breach.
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

/// The same of the server's own lives, in either order: datagram `i` resets stream `id` with H3_REQUEST_REJECTED, and the life replied on it,
/// before the reset or after it.
pub proof fn lemma_rejected_and_replied_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, n: int, id: u64, fs: u64)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len() && ls[j].acts[i] is Sent,
        0 <= k < ls[j].acts[i]->Sent_ps.len() && 0 <= n < ls[j].acts[i]->Sent_ps[k].frames.len(),
        ls[j].acts[i]->Sent_ps[k].frames[n] == (SpecFrame::ResetStream { stream_id: id, error_code: h3::codes::H3_REQUEST_REJECTED, final_size: fs }),
        was_replied(ls[j].acts, id),
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(resets_unreplied);
    reveal(unreplied);
    assert(!unreplied(ls[j].acts, ls[j].acts[i]->Sent_ps));
    assert(!resets_unreplied(ls[j]));
}

/// The near case is accepted: a request answered, then reset with another code.
pub proof fn lemma_replied_reset_kept(l: Life, id: u64, code: u64, fs: u64, at: int, p: SpecOutPacket, gens: Seq<nat>)
    requires
        code != h3::codes::H3_REQUEST_REJECTED,
        p.frames == seq![SpecFrame::ResetStream { stream_id: id, error_code: code, final_size: fs }],
        l.acts == seq![Act::Reply { id }, Act::Sent { at, ps: seq![p], gens }],
    ensures
        resets_unreplied(l) && was_replied(l.acts, id),
{
    reveal(resets_unreplied);
    reveal(unreplied);
    assert(l.acts[0] == (Act::Reply { id }));
}

/// A life that sent no RESET_STREAM.
pub proof fn lemma_never_reset(l: Life)
    requires
        forall|i: int, k: int, n: int|
            0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= k < l.acts[i]->Sent_ps.len() && 0 <= n < l.acts[i]->Sent_ps[k].frames.len()
                ==> !(#[trigger] l.acts[i]->Sent_ps[k].frames[n] is ResetStream),
    ensures
        resets_unreplied(l),
{
    reveal(resets_unreplied);
    reveal(unreplied);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
//# Even when the spin bit is not disabled by
//# the administrator, endpoints MUST disable their use of the spin bit
//# for a random selection of at least one in every 16 network paths, or
//# for one in every 16 connection IDs,
/// RT4-3 (fixed): two 1-RTT packets to one destination connection ID with two spin bits, as of a server that reflects the client's.
pub proof fn lemma_reflected_spin_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, x: int, y: int)
    requires
        0 <= j < ls.len(),
        one_rtt_at(ls[j].acts, i, k) && one_rtt_at(ls[j].acts, x, y),
        ls[j].acts[i]->Sent_ps[k].dcid == ls[j].acts[x]->Sent_ps[y].dcid,
        ls[j].acts[i]->Sent_ps[k].spin != ls[j].acts[x]->Sent_ps[y].spin,
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(dgrams_spun);
    assert(!dgrams_spun(ls[j]));
}

/// The near case is accepted: each destination connection ID may have its own bit.
pub proof fn lemma_ids_spin_apart(l: Life, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        l.acts == seq![Act::Sent { at, ps, gens }],
        forall|k: int, n: int| 0 <= k < ps.len() && 0 <= n < ps.len() && (#[trigger] ps[k]).dcid == (#[trigger] ps[n]).dcid ==> ps[k].spin == ps[n].spin,
    ensures
        dgrams_spun(l),
{
    reveal(dgrams_spun);
}

/// A life whose datagrams all have the bit zero.
pub proof fn lemma_flat_spun(l: Life)
    requires
        forall|i: int, k: int| #[trigger] one_rtt_at(l.acts, i, k) ==> !l.acts[i]->Sent_ps[k].spin,
    ensures
        dgrams_spun(l),
{
    reveal(dgrams_spun);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// RT4-4 (asked; that our lives meet it is row `rt4-small-path`): a PING sent to a path found to carry no 1200 bytes is refused.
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

//! `master::ids_numbered` is what `frame_ok` asks of the number of each NEW_CONNECTION_ID frame, read over the whole life: a life that is
//! `life_ok` has it. It refuses a number skipped, a first frame left out, and one number for two IDs.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_ok_numbered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        f is NewConnectionId,
        frame_ok(h, cfg, l, a, s, k, pn, to, f),
    ensures
        id_numbered(s, f->NewConnectionId_seq, f->NewConnectionId_cid),
{
}

#[verifier::spinoff_prover]
proof fn lemma_one_numbered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        ps[j].frames[i] matches SpecFrame::NewConnectionId { seq, cid, .. } ==> id_numbered(
            sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i),
            seq,
            cid,
        ),
{
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    let f = ps[j].frames[i];
    assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f));
    if f is NewConnectionId {
        lemma_ok_numbered(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f);
    }
}

/// A life that is `life_ok` numbered its IDs.
pub proof fn lemma_life_ids(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        ids_numbered(h, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_numbered(
        h,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies ((#[trigger] fr_at(ps, j, i)).f matches
                SpecFrame::NewConnectionId { seq, cid, .. } ==> id_numbered(sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), seq, cid)) by {
                lemma_one_numbered(h, cfg, l, a, at, ps, gens, j, i);
            }
        }
    }
}

/// A number that is neither among those sent before it nor the next, because it was skipped to or the frames before were left out, is
/// refused.
pub proof fn lemma_number_skipped_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { at, ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] matches
            SpecFrame::NewConnectionId { seq, .. } && {
            let s = seqs_issued(sent_before(h, ls[k].acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i));
            !s.contains(seq) && seq != s.len()
        }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if ids_numbered(h, ls[k]) {
        let (at, ps) = (ls[k].acts[n]->Sent_at, ls[k].acts[n]->Sent_ps);
        assert(dgram_numbered(h, ls[k].acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps));
        assert(fr_at(ps, j, i).f == ps[j].frames[i]);
    }
}

/// Two IDs under one number are refused.
pub proof fn lemma_number_shared_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { at, ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] matches
            SpecFrame::NewConnectionId { seq, cid, .. } && {
            let s = sent_before(h, ls[k].acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i);
            0 <= x < s.len() && (s[x].f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. } && q == seq && d != cid)
        }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if ids_numbered(h, ls[k]) {
        let (at, ps) = (ls[k].acts[n]->Sent_at, ls[k].acts[n]->Sent_ps);
        assert(dgram_numbered(h, ls[k].acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps));
        assert(fr_at(ps, j, i).f == ps[j].frames[i]);
    }
}

} // verus!

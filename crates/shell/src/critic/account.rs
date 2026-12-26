//! Findings against the master statement (`master.rs`; docs/areas, mastercheck). Each takes an account the statement
//! accepts, or a step of one, to a worse one it accepts too; the last forbids what an RFC asks for.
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

/// MM-10: `master`'s measurements are anyone's: all zeros meets F and G whatever the server holds and does.
pub proof fn lemma_free_measurements(h: Seq<Ev>)
    ensures
        ({
            let r = Res { conns: Seq::empty(), mem: 0, steps: Seq::new(clocks(h).len(), |i: int| 0nat), asked: Seq::new(clocks(h).len(), |i: int| 0nat), boot: 0 };
            mem_bounded(r) && cost_ok(h, r) && peak_ok(h, r.asked)
        }),
{
    reveal(peak_ok);
}

/// MM-20 (fixed): a NEW_CONNECTION_ID skips a sequence number, or bears that of the ID of our first packets (RFC 9000 §5.1.1).
pub proof fn lemma_any_sequence_number_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, seq: u64,
    retire_prior_to: u64, cid: Seq<u8>, reset_token: Seq<u8>)
    requires
        seq == 0 || !seqs_issued(s).contains(seq) && seq != seqs_issued(s).len(),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token }),
{
}

/// After a refused first packet alone, the one ID to answer to is the one that packet gave.
proof fn lemma_refused_birth_ids(h: Seq<Ev>, x: Act, d: Seq<u8>, to: Addr)
    requires
        x is Refused,
        d != x->Refused_p.scid,
    ensures
        !cid_for(h, Seq::empty().push(x), d, to),
        !theirs(frames_in(h, Seq::empty().push(x)), Seq::empty().push(x), d),
{
    let a = Seq::<Act>::empty().push(x);
    assert(a.drop_last() =~= Seq::<Act>::empty());
    assert(frames_in(h, a).len() == 0) by {
        assert(frames_in(h, a.drop_last()).len() == 0);
    }
}

/// MM-23 (fixed), which was too strict: a connection whose first packet is refused answers to the ID the client gave (§7.2).
#[verifier::spinoff_prover]
pub proof fn lemma_refused_birth_mute_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        x is Refused,
        ps.len() > 0 && ps[0].dcid != x->Refused_p.scid,
    ensures
        !sent_allowed(h, cfg, l, Seq::empty().push(x), at, ps, gens),
{
    hide(cid_for);
    hide(theirs);
    hide(frames_in);
    hide(frame_ok);
    let a = Seq::<Act>::empty().push(x);
    lemma_refused_birth_ids(h, x, ps[0].dcid, ev_peer(h[at]));
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, 0), 0));
    }
}

/// Every open finding above and in `acts`, `timers`, `drops` and `rtt`, for `critic::lemma_open_findings`.
pub proof fn lemma_account_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: (int, int), n: (u64, u64), p: SpecOutPacket,
    y: Life, to: Addr)
{
    lemma_free_measurements(h);
    crate::critic::stuck::lemma_stuck_findings(h, cfg, l, a, to, p.dcid, n.1, Seq::empty().push(p), Seq::empty().push(0));
    if n.1 % 4 == 2 {
        crate::critic::drops::lemma_unknown_stream_kept(h, cfg, l, a, frames_out(h, a), p.pn, to, n.1, n.0);
    }
    if crate::critic::drops::data_changed(frames_in(h, a), at.0, at.1, n.0 as nat) && !broken(h, cfg, l, a, false, quic::codes::PROTOCOL_VIOLATION) && (
    forall|x: int| 0 <= x < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[x]).f is NewConnectionId)) && (forall|x: int, y: int|
        0 <= x < a.len() && a[x] is Opened && 0 <= y < a[x]->Opened_p.frames.len() ==> !(#[trigger] a[x]->Opened_p.frames[y] is RetireConnectionId)) {
        crate::critic::drops::lemma_changed_data_close(h, cfg, l, a, p.kind, at.0, at.1, n.0 as nat);
    }
    crate::critic::ends::lemma_end_findings(h, cfg, l, a, at.1, p);
    crate::critic::closed::lemma_closed_findings(h, cfg, l, a, p.kind, p.pn, to, n.1);
    crate::critic::retry::lemma_retry_findings(h, cfg, l, a, at.0, Seq::empty(), n.0);
    if ends_in_token(h, Seq::empty().push(l).push(y), at.0) {
        crate::critic::answers::lemma_token_is_given(h, Seq::empty().push(l).push(y), at.0);
    }
}

} // verus!

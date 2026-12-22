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
            let r = Res { conns: Seq::empty(), mem: 0, steps: Seq::new(clocks(h).len(), |i: int| 0nat) };
            mem_bounded(r) && cost_ok(h, r)
        }),
{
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

/// MM-23 (fixed), which was too strict: a connection whose first packet is refused answers to the ID the client gave (§7.2).
pub proof fn lemma_refused_birth_mute_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        x is Refused,
        ps.len() > 0 && ps[0].dcid != x->Refused_p.scid,
    ensures
        !sent_allowed(h, cfg, l, Seq::empty().push(x), at, ps, gens),
{
    let a = Seq::<Act>::empty().push(x);
    assert(a.drop_last() =~= Seq::<Act>::empty());
    assert(frames_in(h, a).len() == 0) by {
        assert(frames_in(h, a.drop_last()).len() == 0);
    }
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, 0), 0));
    }
}

/// Every open finding above and in `acts`, `timers`, `drops` and `rtt`, for `critic::lemma_open_findings`.
pub proof fn lemma_account_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: (int, int), n: (u64, u64), p: SpecOutPacket,
    y: Life, to: Addr)
{
    lemma_free_measurements(h);
    crate::critic::rtt::lemma_rtt_findings(h, cfg, l, a, l.acts[at.1], pkts(h, a)[at.1]);
    crate::critic::drops::lemma_key_finding(h, cfg, l, a, at.0, l.acts[at.1]->Opened_p);
    crate::critic::drops::lemma_rest_finding(h, cfg, Seq::empty().push(l), at.0, n.0 as nat, l.acts[at.1]->Opened_p);
    crate::critic::drops::lemma_twice_finding(h, cfg, l, y, at.0, n.0 as nat, dcid_of(ev_data(h[at.0]))->0, l.acts[at.1]->Opened_p);
    crate::critic::outgoing::lemma_outgoing_findings(h, cfg, l, a, n.1, to, p, l.acts[at.1]->Sent_ps[0], at.0 as nat, n.0);
    crate::critic::stuck::lemma_stuck_findings(h, cfg, l, a, to, p.dcid, n.1, at.0, Seq::empty().push(p), Seq::empty().push(0), at.1, Some(n.0));
    crate::critic::idlimit::lemma_id_limit_findings(cfg, frames_in(h, a), frames_out(h, a), frames_in(h, l.acts)[at.1]);
    crate::critic::acts::lemma_act_findings(h, cfg, l, a, l.acts[0], l.acts[at.1], Some(n.0));
    crate::critic::timers::lemma_timer_findings(h, cfg, l, a, l.acts[at.1], at.0, Seq::empty().push(p), Seq::empty().push(0));
}

} // verus!

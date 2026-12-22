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

/// MM-20: the first NEW_CONNECTION_ID may bear any sequence number, 0 among them, which names the ID of our first packets
/// already (RFC 9000 §5.1.1: "The sequence number of the initial connection ID is 0", and each new one "MUST increase by
/// 1"). A client must end the connection for it (§19.15).
pub proof fn lemma_any_sequence_number(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, seq: u64,
    retire_prior_to: u64, cid: Seq<u8>, reset_token: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
        their_tp(tls(h, cfg, l, a).1).active_connection_id_limit >= 2,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token }),
{
    lemma_none_issued(s);
    let g = frames_in(h, a);
    assert(our_seqs(s, g).insert(seq).subset_of(set![0u64, seq]));
    vstd::set_lib::lemma_len_subset(our_seqs(s, g).insert(seq), set![0u64, seq]);
    assert(set![0u64, seq].len() <= 2);
}

proof fn lemma_none_issued(s: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
    ensures
        seqs_issued(s) == set![0u64],
    decreases s.len(),
{
    if s.len() > 0 {
        assert(!(s[s.len() - 1].f is NewConnectionId));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !((#[trigger] s.drop_last()[i]).f is NewConnectionId) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_none_issued(s.drop_last());
    }
}

/// MM-23, too strict: a connection whose first packet is refused (`act_ok` lets a life begin so) cannot send its close to a
/// client whose connection ID is not empty: `first_scid` is empty for it (RFC 9000 §7.2 has the server use the client's
/// Source Connection ID; §12.4 has the error be a connection error).
pub proof fn lemma_refused_birth_mute(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        x is Refused,
        sent_allowed(h, cfg, l, Seq::empty().push(x), at, ps, gens),
    ensures
        ps[0].dcid.len() == 0,
{
    let a = Seq::<Act>::empty().push(x);
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, 0), 0));
    assert(a.drop_last() =~= Seq::<Act>::empty());
    assert(frames_in(h, a).len() == 0) by {
        assert(frames_in(h, a.drop_last()).len() == 0);
    }
}

/// Every finding above, in `acks`, `acts`, `timers`, `goaway`, `drops`, `paths` and `rtt`, for `critic::lemma_open_findings`.
pub proof fn lemma_account_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: (int, int), n: (u64, u64), s: Seq<Fr>,
    p: SpecOutPacket, r: (Seq<u8>, Seq<u8>))
{
    lemma_free_measurements(h);
    if (forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId)) && their_tp(tls(h, cfg, l, a).1).active_connection_id_limit
        >= 2 {
        lemma_any_sequence_number(h, cfg, l, a, s, p.kind, p.pn, ev_peer(h[at.0]), n.0, n.1, r.0, r.1);
    }
    if sent_allowed(h, cfg, l, Seq::empty().push(l.acts[0]), at.0, Seq::empty().push(p), Seq::empty().push(0)) && l.acts[0] is Refused {
        lemma_refused_birth_mute(h, cfg, l, l.acts[0], at.0, Seq::empty().push(p), Seq::empty().push(0));
    }
    crate::critic::goaway::lemma_goaway_findings(h, cfg, l, a, s, p.pn, ev_peer(h[at.0]), n.0, n.1, l.acts, at.1);
    crate::critic::drops::lemma_drop_findings(h, cfg, l, a, l.acts, at.0, 0, l.acts[at.1]->Opened_p, s[at.1], s, at.1);
    crate::critic::paths::lemma_path_findings(h, cfg, l, a, l.acts[at.1], ev_peer(h[at.0]), pkts(h, a)[at.1], at.1);
    crate::critic::acks::lemma_ack_findings(h, cfg, l, a, at.0, Seq::empty().push(p), Seq::empty().push(0), l.acts[at.1]->Opened_p, h3_seen(h, l, a).goaways, n.0);
    crate::critic::rtt::lemma_rtt_findings(h, cfg, l, a, l.acts[at.1], pkts(h, a)[at.1], at.0, at.1, n.0);
    crate::critic::drops::lemma_key_finding(h, cfg, l, a, at.0, l.acts[at.1]->Opened_p);
    crate::critic::drops::lemma_rest_finding(h, cfg, Seq::empty().push(l), at.0, n.0 as nat, l.acts[at.1]->Opened_p);
    crate::critic::acts::lemma_act_findings(h, cfg, l, a, at.0, l.acts[at.1]);
    crate::critic::timers::lemma_timer_findings(h, cfg, l, a, at.0, l.acts[at.1], p.kind, pkts(h, a)[at.1], Seq::empty().push(p), Seq::empty().push(0));
}

} // verus!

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
    crate::critic::stuck::lemma_stuck_findings(h, cfg, l, a, to, p.dcid, n.1, Seq::empty().push(p), Seq::empty().push(0), Some(n.0));
    if crate::critic::drops::closes_only(Seq::empty().push(p)) {
        crate::critic::drops::lemma_closes_unlimited(n.0, to, Seq::empty().push(p));
    }
    if n.1 % 4 == 2 {
        crate::critic::drops::lemma_unknown_stream_kept(h, cfg, l, a, frames_out(h, a), p.pn, to, n.1, n.0);
    }
    if (last_tick(a) matches Some(t) && stopped(h, t)) && l.out[3].len() <= h3::conn::spec_control::ctrl_preamble().len() && !must_close(h, cfg, l, a)
        && !(closed_by_us(h, a) is Some) {
        crate::critic::drops::lemma_stop_without_goaway(h, cfg, l, a);
    }
    if n.1 % 4 == 2 && high_all(frames_in(h, a)) < max_data(kept_out(h, a), cfg.params@.initial_max_data) {
        crate::critic::drops::lemma_uni_credit_never(h, cfg, l, a, n.1);
    }
    if cfg.params@.initial_max_streams_uni < 3 && tp_ok(h, cfg, l, p.scid) {
        crate::critic::drops::lemma_no_uni_streams(h, cfg, l, p.scid);
    }
    let id = n.1;
    let stop = SpecFrame::StopSending { stream_id: id, error_code: h3::codes::H3_REQUEST_CANCELLED };
    if h3::request::rfc_request_stream(h3_seen(h, l, a).req[id], h3_read(a, id).1).1 is None && times_in(frames_in(h, a), stop) == 0 && !reset_by(
        frames_in(h, a),
        id,
    ) {
        crate::critic::drops::lemma_cancelled_for_size(h, cfg, l, a, frames_out(h, a), p.pn, to, id, n.0);
        if !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && owed_reply(h, cfg, a, id) is Some && !stream_stopped(h, a, id) && !answered(h, cfg, l, a, id) && !clogged(
            h,
            l,
            a,
        ) {
            crate::critic::drops::lemma_owed_whatever_size(h, cfg, l, a, Some(n.0), id);
        }
    }
    if crate::critic::drops::late_crypto(h, cfg, l, a, at.0) && !broken(h, cfg, l, a, false, quic::codes::PROTOCOL_VIOLATION) && !may_close(
        h,
        cfg,
        l,
        a,
        false,
        quic::codes::PROTOCOL_VIOLATION,
    ) {
        crate::critic::drops::lemma_late_crypto_close(h, cfg, l, a, p.kind, at.0);
    }
    if crate::critic::drops::left_behind(h, cfg, l, a) && !broken(h, cfg, l, a, false, quic::codes::PROTOCOL_VIOLATION) && !may_close(
        h,
        cfg,
        l,
        a,
        false,
        quic::codes::PROTOCOL_VIOLATION,
    ) {
        crate::critic::drops::lemma_left_behind_close(h, cfg, l, a, p.kind);
    }
    if tls(h, cfg, l, a).0.phase is Complete {
        crate::critic::drops::lemma_left_behind_passes(Seq::empty(), l.tp, tls(h, cfg, l, a).0, Seq::empty(), Seq::empty());
    }
    if crate::critic::drops::data_changed(frames_in(h, a), at.0, at.1, n.0 as nat) && !broken(h, cfg, l, a, false, quic::codes::PROTOCOL_VIOLATION) && (
    forall|x: int| 0 <= x < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[x]).f is NewConnectionId)) && (forall|x: int, y: int|
        0 <= x < a.len() && a[x] is Opened && 0 <= y < a[x]->Opened_p.frames.len() ==> !(#[trigger] a[x]->Opened_p.frames[y] is RetireConnectionId)) {
        crate::critic::drops::lemma_changed_data_close(h, cfg, l, a, p.kind, at.0, at.1, n.0 as nat);
    }
    if 0 <= at.0 < a.len() && unacked(h, cfg, l, a, at.0) && forall|j: int|
        0 <= j < frames_of(ev_now(h[at.1]), ev_peer(h[at.1]), Seq::empty().push(p)).len() ==> !((#[trigger] frames_of(
            ev_now(h[at.1]),
            ev_peer(h[at.1]),
            Seq::empty().push(p),
        )[j]).f is Ack) {
        crate::critic::acks::lemma_acks_without_end(h, cfg, l, a, at.0, at.1, Seq::empty().push(p), Seq::empty().push(0));
    }
    crate::critic::ends::lemma_end_findings(h, cfg, l, a, at.1, p);
    crate::critic::closed::lemma_closed_findings(h, cfg, l, a, p.kind, p.pn, to, n.1, n.0);
    crate::critic::retry::lemma_retry_findings(h, cfg, l, a, at.0, Seq::empty(), n.0);
    if goaways_ok(h, l) && l.out.contains_key(3) && l.out[3] == h3::conn::spec_control::ctrl_preamble() + h3::conn::spec_control::goaway_frames(Seq::empty().push(n.0)) && n.0
        <= n.1 && owed_reply(h, cfg, a, n.1) is Some && !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !stream_stopped(h, a, n.1) && !reset_by(
        frames_in(h, a),
        n.1,
    ) && !clogged(h, l, a) {
        crate::critic::goaway::lemma_rejected_is_owed(h, cfg, l, a, Some(n.0), Seq::empty().push(n.0), 0, n.1);
    }
    if a.len() > 0 && a.last() is Tls {
        crate::critic::drops::lemma_late_crypto_code(h, cfg, l, a.drop_last(), a.last()->Tls_data, a.last()->Tls_rand);
    }
    if p.frames.len() == 1 && p.frames[0] is NewConnectionId {
        crate::critic::drops::lemma_id_issued_twice(h, cfg, l, a, p, at.0, at.1, to);
    }
}

} // verus!

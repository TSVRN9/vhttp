//! The reason of a close with AEAD_LIMIT_REACHED (`aead_worn::worn_so`), said of the acts alone, is the RFC's (`master::may_close`; RFC 9001
//! §6.6): the packets the log took are those the acts opened, TLS had completed the handshake just when the acts had, and an update that
//! was impossible by the log's packets (`stuck_by`) was so by the acts'.
use vstd::prelude::*;

use crate::aead_worn::*;
use crate::attributed::all_for;
use crate::heard::*;
use crate::heard_fold::*;
use crate::master::*;
use crate::outs::*;
use crate::phase::*;
use crate::theorem::*;
use quic::ack::ack_contains;
use quic::api_spec::p4d::{integ_limit, ku_close_at};
use quic::codes::AEAD_LIMIT_REACHED;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_kp::acks_before;
use quictls::api_spec::qs_rest::app_got;
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::worn_out::*;

verus! {

/// `master::may_close` with AEAD_LIMIT_REACHED.
pub open spec fn aead_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    packets_for(h, l, turn_end(h, a)) > integ_limit() + packets_opened(a) || {
        &&& sealed(a, PacketKind::OneRtt, gen_sent(a)) >= ku_close_at()
        &&& !(hs_complete(h, cfg, l, a) && gen_acked(h, a, gen_sent(a))) || gen_got(a) < gen_sent(a)
    }
}

pub proof fn lemma_spent_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        aead_spent(h, cfg, l, a),
    ensures
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

/// The acts opened as many packets as they say to the log.
proof fn lemma_opened_got(h: Seq<Ev>, a: Seq<Act>)
    ensures
        packets_opened(a) == got_pkts(raw(h, a)).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_opened_got(h, b);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h, a).last() == raw1(h, a.last()));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_opened_log(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>)
    requires
        norm(raw(h, a)) == norm(log),
    ensures
        packets_opened(a) == got_pkts(log).len(),
{
    lemma_opened_got(h, a);
    crate::credit::lemma_pkts_norm(raw(h, a));
    crate::credit::lemma_pkts_norm(log);
}

/// The handshake is complete for TLS when it is by the acts.
#[verifier::spinoff_prover]
proof fn lemma_done_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        norm(raw(h, a)) == norm(q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        ran_ok(q.log, q.tls),
        hs_complete(h, cfg, l, a),
    ensures
        q.tls.hs.phase is Complete,
{
    quictls::api_spec::qs_link::lemma_ran_done(q);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), q.log);
}

/// The acts opened no 1-RTT packet of the generation `g` if the log took none.
#[verifier::spinoff_prover]
proof fn lemma_got_before(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, g: nat)
    requires
        norm(raw(h, a)) == norm(log),
        g >= 1,
        gots_before(log, g),
    ensures
        gen_got(a) < g,
{
    let x = raw(h, a);
    let top = (g - 1) as nat;
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } ==> p.kind is OneRtt ==> gen <= top) by {
        if a[i] is Opened && a[i]->Opened_p.kind is OneRtt {
            assert(x[i] == raw1(h, a[i]));
            let m = lemma_twin(x, log, i);
            assert(app_got(log[m]) == Some((a[i]->Opened_p.pn, a[i]->Opened_gen)));
        }
    }
    lemma_gen_top(a, top);
}

/// A frame received is one of a packet opened, of its kind.
proof fn lemma_frame_of(h: Seq<Ev>, a: Seq<Act>, i: int) -> (m: int)
    requires
        0 <= i < frames_in(h, a).len(),
    ensures
        0 <= m < a.len(),
        a[m] matches Act::Opened { p, .. } && p.frames.contains(frames_in(h, a)[i].f) && p.kind == frames_in(h, a)[i].k,
    decreases a.len(),
{
    let b = a.drop_last();
    let n = frames_in(h, b).len() as int;
    if i < n {
        let m = lemma_frame_of(h, b, i);
        assert(a[m] == b[m]);
        m
    } else {
        assert(a.last()->Opened_p.frames[i - n] == frames_in(h, a)[i].f);
        a.len() - 1
    }
}

/// The acts opened no acknowledgment of the 1-RTT packet `pn` if the log's packets name none so high.
#[verifier::spinoff_prover]
proof fn lemma_unheard(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, n: u64, pn: u64)
    requires
        norm(raw(h, a)) == norm(log),
        acks_before(log, n),
        n <= pn,
    ensures
        !ack_got(h, a, PacketKind::OneRtt, pn),
{
    let x = raw(h, a);
    if ack_got(h, a, PacketKind::OneRtt, pn) {
        let i = choose|i: int| 0 <= i < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[i]).k is OneRtt && (frames_in(h, a)[i].f
            matches SpecFrame::Ack(x) && ack_contains(x, pn));
        let f = frames_in(h, a)[i].f->Ack_0;
        let m = lemma_frame_of(h, a, i);
        assert(x[m] == raw1(h, a[m]));
        let y = lemma_twin(x, log, m);
        assert(log[y] is Got && log[y]->Got_p == a[m]->Opened_p);
        assert(log[y]->Got_p.frames.contains(SpecFrame::Ack(f)));
        crate::key_early::lemma_ack_top(f, pn);
    }
}

/// So none of a packet sent with the keys whose first packet was `n`.
#[verifier::spinoff_prover]
proof fn lemma_unacked(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, n: u64, g: nat)
    requires
        norm(raw(h, a)) == norm(log),
        acks_before(log, n),
        shaped(a),
        from_first(a, Some(n), g),
    ensures
        !gen_acked(h, a, g),
{
    if gen_acked(h, a, g) {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[i]->Sent_gens[j] == g
                && ack_got(h, a, PacketKind::OneRtt, a[i]->Sent_ps[j].pn);
        let ps = a[i]->Sent_ps;
        assert(shape_ok(ps, a[i]->Sent_gens));
        assert(j == ps.len() - 1);
        lemma_unheard(h, a, log, n, ps[j].pn);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.
/// A connection that closed for the limits of a life has the RFC's reason, where each datagram given to life `j` is attributed to it.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_for(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer)
    requires
        all_for(h, ls, o),
        0 <= j < ls.len(),
        worn_so(h, o, j, turn_end(h, a) as int, a, q.log, q.tls.hs.phase is Complete),
        norm(raw(h, a)) == norm(q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == ls[j].tp,
        ran_ok(q.log, q.tls),
    ensures
        aead_spent(h, cfg, ls[j], a),
{
    let l = ls[j];
    if failed_out(h, o, j, turn_end(h, a) as int, q.log) {
        lemma_pkts_for(h, ls, o, j, turn_end(h, a) as int);
        lemma_opened_log(h, a, q.log);
    } else {
        let done = q.tls.hs.phase is Complete;
        let g = gen_sent(a);
        let n = choose|n: u64| #[trigger] key_held_by(a, q.log, done, n);
        if !done {
            if hs_complete(h, cfg, l, a) {
                lemma_done_by(h, cfg, l, a, q);
            }
        } else if g >= 1 && gots_before(q.log, g) {
            lemma_got_before(h, a, q.log, g);
        } else {
            lemma_unacked(h, a, q.log, n, g);
        }
    }
}

} // verus!

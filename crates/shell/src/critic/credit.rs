//! `master::credit_kept` is what `frame_ok` asks of each STREAM frame, read over the whole life: a life that is `life_ok` has it, so it adds
//! nothing to the master theorem and only names what is proved of it (docs/areas/cl-lift.md). It refuses data past the credit, and a
//! history that leaves out where the credit came from.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// What `packet_allowed` says of one frame.
#[verifier::spinoff_prover]
proof fn lemma_frame_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        frame_within(tls(h, cfg, l, a).1, frames_in(h, a), sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), fr_at(ps, j, i)),
{
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    let f = ps[j].frames[i];
    assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f));
}

/// A life that is `life_ok` kept to the credit.
pub proof fn lemma_life_credit(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        credit_kept(h, cfg, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_within(
        h,
        cfg,
        l,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies frame_within(
                tls(h, cfg, l, a).1,
                frames_in(h, a),
                sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i),
                #[trigger] fr_at(ps, j, i),
            ) by {
                lemma_frame_kept(h, cfg, l, a, at, ps, gens, j, i);
            }
        }
    }
}

/// Data past what the client let us send, on its stream or in all, as the acts before it say, is refused.
pub proof fn lemma_past_credit_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { at, ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] matches
            SpecFrame::Stream { stream_id, offset, data, .. } && {
            let a = ls[k].acts.take(n);
            let (ev, g) = (tls(h, cfg, ls[k], a).1, frames_in(h, a));
            ||| offset + data.len() > may_send(ev, g, stream_id)
            ||| high_all(sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i).push(fr_at(ps, j, i))) > may_send_all(ev, g)
        }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let l = ls[k];
    if credit_kept(h, cfg, l) {
        let ps = l.acts[n]->Sent_ps;
        let at = l.acts[n]->Sent_at;
        assert(dgram_within(h, cfg, l, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps));
        assert(fr_at(ps, j, i).f == ps[j].frames[i]);
    }
}

/// Nothing received, nothing granted.
proof fn lemma_no_grant(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|x: int| 0 <= x < a.len() ==> !((#[trigger] a[x]) is Opened) && !(a[x] is Tls),
    ensures
        frames_in(h, a) == Seq::<Fr>::empty(),
        tls(h, cfg, l, a).1 == Seq::<tls::flight::SpecTlsEvent>::empty(),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert(a.last() == a[a.len() - 1]);
        assert forall|x: int| 0 <= x < q.len() implies !((#[trigger] q[x]) is Opened) && !(q[x] is Tls) by {
            assert(q[x] == a[x]);
        }
        lemma_no_grant(h, cfg, l, q);
        assert(frames_in(h, a) =~= frames_in(h, q));
    }
}

/// A life that sent data and leaves out the packets and the ClientHello that gave it credit is refused.
pub proof fn lemma_grant_left_out_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        forall|x: int| 0 <= x < n ==> !((#[trigger] ls[k].acts[x]) is Opened) && !(ls[k].acts[x] is Tls),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i] matches
            SpecFrame::Stream { data, .. } && data.len() > 0),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    assert forall|x: int| 0 <= x < a.len() implies !((#[trigger] a[x]) is Opened) && !(a[x] is Tls) by {
        assert(a[x] == ls[k].acts[x]);
    }
    lemma_no_grant(h, cfg, ls[k], a);
    lemma_past_credit_rejects(h, cfg, ls, k, n, j, i);
}

} // verus!

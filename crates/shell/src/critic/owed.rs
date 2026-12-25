//! What A3 (`master::replies_owed`) is held to: a response other than the owed one, one written twice, a STREAM frame that is no piece
//! of its stream, or sent before the request was answered, is refused; and a life that is `life_ok` has it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::owed::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::response_wire;
use quic::frame::SpecFrame;

verus! {

/// A life that is `life_ok` has `replies_owed`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        replies_owed(h, cfg, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies says_owed(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        lemma_act_owed(h, cfg, l, l.acts.take(i), l.acts[i]);
    }
}

proof fn lemma_act_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
    ensures
        says_owed(h, cfg, l, a, x),
{
    match x {
        Act::Sent { at, ps, gens } => {
            assert(sent_allowed(h, cfg, l, a, at, ps, gens));
            lemma_sent_said(h, cfg, l, a, at, ps, gens);
        },
        Act::Reply { id } => {
            assert(owed_reply(h, cfg, a, id) is Some && !was_replied(a, id) && holds_owed(h, cfg, l, a, id));
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sent_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<quic::datagram::SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        says_owed(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    hide(answered);
    assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies stream_said(
        h, cfg, l, a, #[trigger] ps[x].frames[y]) by {
        assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, x), x));
        let _ = ps[x].frames[y];
    }
}

/// A response that is not the one owed to the bytes read.
pub proof fn lemma_wrong_reply_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, id: u64)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] == (Act::Reply { id }),
        !(owed_reply(h, cfg, ls[j].acts.take(i), id) matches Some(r) && response_wire(ls[j].out[id], r)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!says_owed(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]));
    assert(!replies_owed(h, cfg, ls[j]));
}

/// A second response on a stream.
pub proof fn lemma_reply_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, id: u64)
    requires
        0 <= j < ls.len(),
        0 <= k < i < ls[j].acts.len(),
        ls[j].acts[i] == (Act::Reply { id }),
        ls[j].acts[k] == (Act::Reply { id }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(i);
    assert(a[k] == (Act::Reply { id }));
    assert(!says_owed(h, cfg, ls[j], a, ls[j].acts[i]));
    assert(!replies_owed(h, cfg, ls[j]));
}

/// A STREAM frame of a datagram sent: the `Reply` before it left out, its bytes not the stream's there, or a FIN before the end.
pub proof fn lemma_unsaid_frame_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, x: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        0 <= x < ls[j].acts[i]->Sent_ps.len(),
        0 <= y < ls[j].acts[i]->Sent_ps[x].frames.len(),
        ls[j].acts[i]->Sent_ps[x].frames[y] matches SpecFrame::Stream { stream_id, offset, data, fin } && (stream_id % 4 == 0 && !was_replied(
            ls[j].acts.take(i), stream_id) || !is_piece(data, ls[j].out[stream_id], offset) || fin && offset + data.len()
            != ls[j].out[stream_id].len() || stream_id % 4 != 0 && stream_id != 3),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(i);
    assert(!stream_said(h, cfg, ls[j], a, ls[j].acts[i]->Sent_ps[x].frames[y]));
    assert(!says_owed(h, cfg, ls[j], a, ls[j].acts[i]));
    assert(!replies_owed(h, cfg, ls[j]));
}

} // verus!

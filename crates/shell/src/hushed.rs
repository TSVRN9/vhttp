//! RFC 9000 §13.3, §3.3: no datagram of a life whose client stayed at one address sends stream data again once recovery took in its
//! acknowledgment, nor resets a stream once recovery took in that the client had it whole, or had its reset (`hushed`). From quic's
//! `ld_reported::sends_anew`: the streams were told by then.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_fits::*;
use crate::home_lasting::{lemma_linked_weave, linked};
use crate::home_short::{lemma_flown_one, lemma_frame_flown, lemma_record_of};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, tied, Flown};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_anew::drawn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_caught::all_low;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_held::{acks_rec, bears};
use quic::api_spec::ld_held::Claim;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_reported::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{after_acked, ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sized::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::same_packet;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rec_frames::{desc_spec, descs, frame_fits};
use quic::sent::RecFrame;

verus! {

/// `reached_them`, by a packet whose acknowledgment recovery took in (`Counted`).
pub open spec fn told_them(h: Seq<Ev>, a: Seq<Act>, carries: spec_fn(Fr) -> bool) -> bool {
    exists|i: int|
        0 <= i < frames_out(h, a).len() && carries(#[trigger] frames_out(h, a)[i]) && is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
            && is_counted(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

/// Frame `x` resets stream `id`;
pub open spec fn cuts(x: Fr, id: u64) -> bool {
    x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id
}

/// ... has its end;
pub open spec fn ends(x: Fr, id: u64) -> bool {
    x.f matches SpecFrame::Stream { stream_id, fin, .. } && stream_id == id && fin
}

/// ... has byte `o` of it.
pub open spec fn holds_byte(x: Fr, id: u64, o: nat) -> bool {
    x.f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset <= o < offset + data.len()
}

pub open spec fn byte_told(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    told_them(h, a, |x: Fr| holds_byte(x, id, o))
}

/// Recovery took in that the client has our reset of stream `id`, or its end and the `n` bytes sent on it.
#[verifier::opaque]
pub open spec fn through_told(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat) -> bool {
    ||| told_them(h, a, |x: Fr| cuts(x, id))
    ||| told_them(h, a, |x: Fr| ends(x, id)) && forall|o: nat| o < n ==> #[trigger] byte_told(h, a, id, o)
}

/// Frame `f` says nothing that recovery took in as acknowledged after the acts `a`: no STREAM frame begins with it, and no stream that is
/// over is reset.
pub open spec fn says_new(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { .. } => !told_first(h, a, f),
        SpecFrame::ResetStream { stream_id, final_size, .. } => !through_told(h, a, stream_id, final_size as nat),
        _ => true,
    }
}

/// `says_new` of each frame of the packets `ps`.
#[verifier::opaque]
pub open spec fn hushed(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> says_new(h, a, #[trigger] ps[i].frames[j])
}

/// Frame `f` makes the claim `q` of a stream.
pub open spec fn claims(f: SpecFrame, q: Claim) -> bool {
    match q {
        Claim::Byte { id, at } => f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset <= at < offset + data.len(),
        Claim::End { id } => f matches SpecFrame::Stream { stream_id, fin, .. } && stream_id == id && fin,
        Claim::Is(g) => f is ResetStream && desc_spec(f) == Some(g),
        _ => false,
    }
}

/// Closes send no stream data, and reset no stream.
pub proof fn lemma_close_hushed(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        crate::recs::all_close(ps),
    ensures
        hushed(h, a, ps),
{
    reveal(hushed);
}

/// Frame `i` of the acts `f` was acknowledged and taken in: the history's first `p` steps reported each claim `q` of a stream it carries.
#[verifier::spinoff_prover]
proof fn lemma_told_here(h: Seq<Ev>, f: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, fs: Seq<Flown>, p: int, i: int, q: Claim)
    requires
        ld_ok(r),
        all_low(r),
        0 <= p <= r.steps.len(),
        linked(f, r, p),
        tied(sents(r.steps), fs, m),
        flights(h, f).is_prefix_of(fs),
        n_sent(r, p) <= flights(h, f).len(),
        apart_all(pkts(h, f)),
        0 <= i < frames_out(h, f).len(),
        claims(frames_out(h, f)[i].f, q),
        is_acked(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn),
        is_counted(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn),
    ensures
        told_once(r, p, q),
{
    let x = frames_out(h, f)[i];
    let (n, j) = lemma_frame_flown(h, f, i);
    let c = flights(h, f)[n].p;
    assert(fs[n] == flights(h, f)[n]);
    lemma_record_in(r, m, fs, n);
    let d = desc_spec(x.f)->0;
    lemma_desc_in(c.frames, j, d);
    assert(frame_fits(c.frames[j]));
    let ds = sents(r.steps)[n].1.frames;
    let e = choose|e: int| 0 <= e < ds.len() && ds[e] == d;
    assert(x.k is OneRtt) by {
        assert(!(ds[e] is Crypto));
    }
    assert(quic::api_spec::ld_fence::acked(r, p, x.k).contains(x.pn)) by {
        reveal(linked);
        reveal(crate::home_lasting::known);
    }
    assert(drawn(r, p, x.k, x.pn)) by {
        reveal(linked);
        reveal(crate::home_lasting::tallied);
    }
    let (t, y) = choose|t: int, y: int| 0 <= t < p && #[trigger] quic::api_spec::ld_fence::acks_at(r, t, x.k, y) && r.at(t).fl[sp(x.k)][y].pn == x.pn;
    let s = r.at(t).fl[sp(x.k)][y];
    assert(holds(r.at(t).fl[sp(x.k)], x.pn));
    let z = lemma_flying_sent(r, t, x.k, x.pn);
    lemma_sents_grow(r.steps, t, p);
    assert(z < flights(h, f).len());
    assert(fs[z] == flights(h, f)[z]);
    lemma_record_in(r, m, fs, z);
    lemma_flown_one(h, f, n, z);
    assert(same_packet(sents(r.steps)[z].1, s));
    assert(s.frames == after_acked(s).frames);
    assert(sents(r.steps)[z].1.frames == after_acked(sents(r.steps)[z].1).frames);
    assert(s.frames[e] == d);
    assert(bears(s.frames, q));
    assert(acks_rec(r, t, y));
    lemma_drawn_told(r, p, t, y, q);
}

/// So is each claim of a frame that recovery took in (`told_them`).
proof fn lemma_told_them(h: Seq<Ev>, f: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, fs: Seq<Flown>, p: int, carries: spec_fn(Fr) -> bool, q: Claim)
    requires
        ld_ok(r),
        all_low(r),
        0 <= p <= r.steps.len(),
        linked(f, r, p),
        tied(sents(r.steps), fs, m),
        flights(h, f).is_prefix_of(fs),
        n_sent(r, p) <= flights(h, f).len(),
        apart_all(pkts(h, f)),
        told_them(h, f, carries),
        forall|x: Fr| #[trigger] carries(x) ==> claims(x.f, q),
    ensures
        told_once(r, p, q),
{
    let i = choose|i: int|
        0 <= i < frames_out(h, f).len() && carries(#[trigger] frames_out(h, f)[i]) && is_acked(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn)
            && is_counted(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn);
    lemma_told_here(h, f, r, m, fs, p, i, q);
}

/// The history reported so of a stream that is through.
#[verifier::spinoff_prover]
proof fn lemma_through_here(h: Seq<Ev>, f: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, fs: Seq<Flown>, p: int, id: u64, n: nat)
    requires
        ld_ok(r),
        all_low(r),
        0 <= p <= r.steps.len(),
        linked(f, r, p),
        tied(sents(r.steps), fs, m),
        flights(h, f).is_prefix_of(fs),
        n_sent(r, p) <= flights(h, f).len(),
        apart_all(pkts(h, f)),
        through_told(h, f, id, n),
    ensures
        through_once(r, p, id, n),
{
    reveal(through_told);
    reveal(through_once);
    if told_them(h, f, |x: Fr| cuts(x, id)) {
        let i = choose|i: int|
            0 <= i < frames_out(h, f).len() && cuts(#[trigger] frames_out(h, f)[i], id) && is_acked(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn)
                && is_counted(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn);
        if let SpecFrame::ResetStream { error_code, final_size, .. } = frames_out(h, f)[i].f {
            lemma_told_here(h, f, r, m, fs, p, i, quic::streams::is(RecFrame::ResetStream { id, code: error_code, final_size }));
        }
    } else {
        lemma_told_them(h, f, r, m, fs, p, |x: Fr| ends(x, id), Claim::End { id });
        assert forall|o: nat| o < n implies told_once(r, p, #[trigger] quic::streams::byte(id, o)) by {
            assert(byte_told(h, f, id, o));
            lemma_told_them(h, f, r, m, fs, p, |x: Fr| holds_byte(x, id, o), quic::streams::byte(id, o));
        }
    }
}

/// `home_short::lemma_record_of`, of the packets in flight themselves.
#[verifier::spinoff_prover]
proof fn lemma_record_in(r: LdRun, m: Map<PathId, Addr>, fs: Seq<Flown>, n: int)
    requires
        ld_ok(r),
        all_low(r),
        tied(sents(r.steps), fs, m),
        0 <= n < fs.len(),
    ensures
        n < sents(r.steps).len(),
        ({
            let (x, p) = (sents(r.steps)[n], fs[n].p);
            &&& x.0 == p.kind && x.1.pn == p.pn && x.1.frames == descs(p.frames) && elic(p)
            &&& x.0 is OneRtt || quic::api_spec::ld_held::low_ok(x.1)
            &&& forall|i: int| 0 <= i < p.frames.len() ==> frame_fits(#[trigger] p.frames[i])
        }),
{
    reveal(tied);
    assert(crate::recs::recorded(sents(r.steps)[n], fs[n], m));
    lemma_sent_of(r, n);
    lemma_packet_fits(fs[n].p);
}

/// Datagram `n` of a transmit, after the acts before it, recovery's among them or not.
#[verifier::spinoff_prover]
pub proof fn lemma_hushed_act(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        all_low(r),
        linked(b, r, o),
        b.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == b + xs.take(n),
        apart_all(pkts(h, f)),
    ensures
        hushed(h, f, xs[n]->Sent_ps),
{
    let ps = xs[n]->Sent_ps;
    let s = stop(r, true, o, xs, n);
    lemma_starts_flights(h, r, true, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    let fs = flights(h, b) + flights(h, xs);
    let p = lemma_linked_before(h, r, o, b, xs, m, n, f);
    assert forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() implies says_new(h, f, #[trigger] ps[i].frames[j]) by {
        let g = ps[i].frames[j];
        if let SpecFrame::ResetStream { stream_id, final_size, .. } = g {
            if through_told(h, f, stream_id, final_size as nat) {
                lemma_through_here(h, f, r, m, fs, p, stream_id, final_size as nat);
                let v = lemma_flown_anew(h, r, o, b, xs, m, n, i, j);
                lemma_through_later(r, p, v, stream_id, final_size as nat);
            }
        } else if g is Stream && told_first(h, f, g) {
            let w = choose|w: int| 0 <= w < frames_out(h, f).len() && says_first(#[trigger] frames_out(h, f)[w], g) && is_acked(f, frames_out(h, f)[w].k, frames_out(h, f)[w].pn)
                && is_counted(f, frames_out(h, f)[w].k, frames_out(h, f)[w].pn);
            lemma_told_here(h, f, r, m, fs, p, w, first_said(g));
            let v = lemma_flown_anew(h, r, o, b, xs, m, n, i, j);
            lemma_told_later(r, p, v, first_said(g));
        }
    }
    reveal(hushed);
}

/// How far recovery's history had come at the acts `f`.
#[verifier::spinoff_prover]
pub proof fn lemma_linked_before(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>) -> (p: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        linked(b, r, o),
        b.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == b + xs.take(n),
    ensures
        0 <= p <= stop(r, true, o, xs, n) <= r.steps.len(),
        linked(f, r, p),
        n_sent(r, p) <= flights(h, f).len(),
        flights(h, f) == flights(h, b) + flights(h, xs.take(n)),
{
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(0 <= o) by {
        reveal(starts_at);
    }
    if f == weave(r, m, true, o, b, xs, n) {
        lemma_linked_weave(h, r, o, b, xs, m, n);
        lemma_judged_weave(h, r, m, true, o, b, xs, m, n);
        stop(r, true, o, xs, n)
    } else {
        let zs = xs.take(n);
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Acked || zs[i] is Lost || zs[i] is Counted || zs[i] is Persist) by {
            assert(zs[i] == xs[i]);
        }
        crate::home_lasting::lemma_linked_more(b, zs, r, o);
        lemma_flights_cat(h, b, zs);
        assert(n_sent(r, o) == flights(h, b).len()) by {
            reveal(even);
        }
        o
    }
}

/// The step that sent the packet of the datagram's STREAM or RESET_STREAM frame began with nothing reported.
#[verifier::spinoff_prover]
proof fn lemma_flown_anew(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, i: int, j: int) -> (v: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n < xs.len(),
        xs[n] is Sent,
        0 <= i < xs[n]->Sent_ps.len(),
        0 <= j < xs[n]->Sent_ps[i].frames.len(),
        xs[n]->Sent_ps[i].frames[j] is Stream || xs[n]->Sent_ps[i].frames[j] is ResetStream,
    ensures
        stop(r, true, o, xs, n) <= v <= r.steps.len(),
        frame_anew(r, v, xs[n]->Sent_ps[i].frames[j]),
{
    let ps = xs[n]->Sent_ps;
    let g = ps[i].frames[j];
    assert(quic::payload::ack_eliciting(quic::frame::spec_frame_type(g))) by {
        assert(8u64 | 0 | 2 | 0 == 10 && 8u64 | 4 | 2 | 0 == 14 && 8u64 | 0 | 2 | 1 == 11 && 8u64 | 4 | 2 | 1 == 15) by (bit_vector);
    }
    assert(elic(ps[i]));
    let e = crate::home_ack::lemma_flying_at(ps, i);
    let v = lemma_mark_flown(h, r, o, b, xs, m, n, e);
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(step_anew(r, v)) by {
        reveal(polls_on);
        reveal(sends_anew);
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let x = r.steps[v].act->Sent_r;
    let z = lemma_sent_in(r, v);
    lemma_packet_fits(ps[i]);
    let d = desc_spec(g)->0;
    lemma_desc_in(ps[i].frames, j, d);
    assert(frame_fits(ps[i].frames[j]));
    let w = choose|w: int| 0 <= w < x.frames.len() && x.frames[w] == d;
    assert(rec_anew(r, v, x.frames[w]));
    assert(g is Stream ==> first_of(d) == first_said(g));
    v
}

} // verus!

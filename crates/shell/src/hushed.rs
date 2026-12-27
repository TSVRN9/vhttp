//! RFC 9000 §13.3, §3.3: no datagram of a life whose client stayed at one address sends stream data again once recovery took in its
//! acknowledgment (`hushed`). From quic's `ld_reported::sends_anew`: the streams were told by then.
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

/// No STREAM frame of the packets `ps` begins, after the acts `a`, with what recovery took in as acknowledged.
#[verifier::opaque]
pub open spec fn hushed(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (#[trigger] ps[i].frames[j]) is Stream ==> !told_first(h, a, ps[i].frames[j])
}

/// Closes send no stream data.
pub proof fn lemma_close_hushed(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        crate::recs::all_close(ps),
    ensures
        hushed(h, a, ps),
{
    reveal(hushed);
}

/// Frame `i` of the acts `f` was acknowledged and taken in: the history's first `p` steps reported what it carries.
#[verifier::spinoff_prover]
proof fn lemma_told_here(h: Seq<Ev>, f: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, fs: Seq<Flown>, p: int, i: int, g: SpecFrame)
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
        g is Stream,
        says_first(frames_out(h, f)[i], g),
        is_acked(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn),
        is_counted(f, frames_out(h, f)[i].k, frames_out(h, f)[i].pn),
    ensures
        told_once(r, p, first_said(g)),
{
    let x = frames_out(h, f)[i];
    let (n, j) = lemma_frame_flown(h, f, i);
    let q = flights(h, f)[n].p;
    assert(fs[n] == flights(h, f)[n]);
    lemma_record_in(r, m, fs, n);
    let d = desc_spec(x.f)->0;
    lemma_desc_in(q.frames, j, d);
    assert(frame_fits(q.frames[j]));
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
    assert(bears(s.frames, first_said(g)));
    assert(acks_rec(r, t, y));
    lemma_drawn_told(r, p, t, y, first_said(g));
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
    assert forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (#[trigger] ps[i].frames[j]) is Stream implies !told_first(h, f, ps[i].frames[j]) by {
        let g = ps[i].frames[j];
        if told_first(h, f, g) {
            let w = choose|w: int| 0 <= w < frames_out(h, f).len() && says_first(#[trigger] frames_out(h, f)[w], g) && is_acked(f, frames_out(h, f)[w].k, frames_out(h, f)[w].pn)
                && is_counted(f, frames_out(h, f)[w].k, frames_out(h, f)[w].pn);
            lemma_told_here(h, f, r, m, fs, p, w, g);
            lemma_flown_anew(h, r, o, b, xs, m, n, i, j);
            let v = choose|v: int| s <= v <= r.steps.len() && !#[trigger] told_once(r, v, first_said(g));
            lemma_told_later(r, p, v, first_said(g));
        }
    }
    reveal(hushed);
}

/// How far recovery's history had come at the acts `f`.
#[verifier::spinoff_prover]
proof fn lemma_linked_before(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>) -> (p: int)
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

/// The step that sent the packet of the datagram's STREAM frame began with nothing reported.
#[verifier::spinoff_prover]
proof fn lemma_flown_anew(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, i: int, j: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n < xs.len(),
        xs[n] is Sent,
        0 <= i < xs[n]->Sent_ps.len(),
        0 <= j < xs[n]->Sent_ps[i].frames.len(),
        xs[n]->Sent_ps[i].frames[j] is Stream,
    ensures
        exists|v: int| stop(r, true, o, xs, n) <= v <= r.steps.len() && !#[trigger] told_once(r, v, first_said(xs[n]->Sent_ps[i].frames[j])),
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
    assert(x.frames[w] is Stream);
    assert(first_of(d) == first_said(g));
    assert(!told_once(r, v, first_said(g)));
}

} // verus!

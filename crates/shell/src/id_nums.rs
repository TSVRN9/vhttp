//! The NEW_CONNECTION_ID frames a life sent number our connection IDs as RFC 9000 §5.1.1 has it (part of master clause B10,
//! `master::ids_numbered`): each repeats an earlier frame's ID under its number, or has the next number. quic says it of all a connection
//! logged (`ids_logged`); a life sent what its connection logged (`logs_ok`), and only a transmit adds to that. By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::causes::lemma_transmit_acts;
#[cfg(verus_keep_ghost)]
use crate::credit::*;
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::numbers::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::cid::{ids_in_step, ids_top};
#[cfg(verus_keep_ghost)]
use quic::conn::{ids_of, sent_frames};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{ids_logged, log_frames};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// =====================================================================================================================
// The frames in order
// =====================================================================================================================

/// The frames of the datagrams `s`, in order.
pub open spec fn flat(s: Seq<Seq<SpecOutPacket>>) -> Seq<SpecFrame>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        flat(s.drop_last()) + sent_frames(s.last())
    }
}

/// Their NEW_CONNECTION_ID frames are numbered as they should be.
#[verifier::opaque]
pub open spec fn in_step(s: Seq<Seq<SpecOutPacket>>) -> bool {
    ids_in_step(ids_of(flat(s)))
}

pub proof fn lemma_log_flat(log: Seq<SpecOutDatagram>)
    ensures
        flat(log.map_values(|l: SpecOutDatagram| l.packets)) == log_frames(log),
    decreases log.len(),
{
    let m = log.map_values(|l: SpecOutDatagram| l.packets);
    if log.len() > 0 {
        assert(m.drop_last() =~= log.drop_last().map_values(|l: SpecOutDatagram| l.packets));
        lemma_log_flat(log.drop_last());
    }
    assert(flat(m) =~= log_frames(log));
}

/// The frames of a life's acts are those of its datagrams.
pub proof fn lemma_acts_flat(h: Seq<Ev>, a: Seq<Act>)
    ensures
        bare(frames_out(h, a)) == flat(sents(a)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(bare(frames_out(h, a)) =~= flat(sents(a)));
    } else {
        let q = a.drop_last();
        lemma_acts_flat(h, q);
        if let Act::Sent { at, ps, .. } = a.last() {
            lemma_bare_of(ev_now(h[at]), ev_peer(h[at]), ps);
            lemma_bare_cat(frames_out(h, q), frames_of(ev_now(h[at]), ev_peer(h[at]), ps));
            assert(sents(a).drop_last() =~= sents(q));
        } else {
            assert(frames_out(h, a) =~= frames_out(h, q));
        }
    }
}

/// The frames of the acts so far begin those of all.
proof fn lemma_out_prefix(h: Seq<Ev>, a: Seq<Act>, m: int)
    requires
        0 <= m <= a.len(),
    ensures
        frames_out(h, a.take(m)).is_prefix_of(frames_out(h, a)),
    decreases a.len(),
{
    if m == a.len() {
        assert(a.take(m) =~= a);
    } else {
        let q = a.drop_last();
        lemma_out_prefix(h, q, m);
        assert(q.take(m) =~= a.take(m));
    }
}

/// A frame of a life comes right after those `sent_before` it, among all.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_place(h: Seq<Ev>, acts: Seq<Act>, n: int, j: int, i: int)
    requires
        0 <= n < acts.len(),
        acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len(),
    ensures
        acts[n] matches Act::Sent { at, ps, .. } ==> bare(sent_before(h, acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i)).push(
            ps[j].frames[i],
        ).is_prefix_of(bare(frames_out(h, acts))),
{
    if let Act::Sent { at, ps, .. } = acts[n] {
        let (now, to, a) = (ev_now(h[at]), ev_peer(h[at]), acts.take(n));
        let b = acts.take(n + 1);
        lemma_out_prefix(h, acts, n + 1);
        assert(b.drop_last() =~= a && b.last() == acts[n]);
        let (o, d) = (frames_out(h, a), frames_of(now, to, ps));
        assert(frames_out(h, b) == o + d);
        lemma_place(now, to, ps, j, i);
        let e = frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i));
        assert(sent_before(h, a, now, to, ps, j, i) =~= o + e);
        lemma_after(o, d, frames_out(h, acts), e, ps[j].frames[i]);
    }
}

// =====================================================================================================================
// Numbers
// =====================================================================================================================

/// What begins a list in step is in step.
proof fn lemma_step_prefix(p: Seq<SpecFrame>, r: Seq<SpecFrame>)
    requires
        ids_in_step(ids_of(p + r)),
    ensures
        ids_in_step(ids_of(p)),
    decreases r.len(),
{
    if r.len() == 0 {
        assert(p + r =~= p);
    } else {
        let q = r.drop_last();
        assert((p + r).drop_last() =~= p + q);
        if ids_of(p + r) != ids_of(p + q) {
            assert(ids_of(p + r).drop_last() =~= ids_of(p + q));
        }
        lemma_step_prefix(p, q);
    }
}

/// The IDs of a list in step: number 1 up to the top each has one ID.
proof fn lemma_step_ids(t: Seq<(u64, Seq<u8>)>)
    requires
        ids_in_step(t),
    ensures
        forall|i: int| 0 <= i < t.len() ==> 1 <= (#[trigger] t[i]).0 <= ids_top(t),
        forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && (#[trigger] t[i]).0 == (#[trigger] t[j]).0 ==> t[i].1 == t[j].1,
    decreases t.len(),
{
    if t.len() > 0 {
        let q = t.drop_last();
        lemma_step_ids(q);
        assert forall|i: int| 0 <= i < t.len() - 1 implies #[trigger] t[i] == q[i] by {}
        if q.contains(t.last()) {
            let x = choose|x: int| 0 <= x < q.len() && q[x] == t.last();
            assert(q[x].0 <= ids_top(q));
        }
    }
}

/// What the frames `s` issued: 0, and 1 up to the top.
proof fn lemma_issued(s: Seq<Fr>)
    requires
        ids_in_step(ids_of(bare(s))),
    ensures
        forall|q: u64| #[trigger] seqs_issued(s).contains(q) <==> q <= ids_top(ids_of(bare(s))),
        seqs_issued(s).finite() && seqs_issued(s).len() == ids_top(ids_of(bare(s))) + 1,
        forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> ids_of(bare(s)).contains((seq, cid))),
    decreases s.len(),
{
    let t = ids_of(bare(s));
    if s.len() == 0 {
        assert(seqs_issued(s) =~= Set::<u64>::empty().insert(0u64));
    } else {
        let q = s.drop_last();
        let t0 = ids_of(bare(q));
        assert(bare(s).drop_last() =~= bare(q));
        assert(bare(s).last() == s.last().f);
        if let SpecFrame::NewConnectionId { seq, cid, .. } = s.last().f {
            assert(t == t0.push((seq, cid)));
            assert(t.drop_last() =~= t0);
            lemma_issued(q);
            lemma_step_ids(t0);
            if t0.contains((seq, cid)) {
                let x = choose|x: int| 0 <= x < t0.len() && t0[x] == (seq, cid);
                assert(t0[x].0 <= ids_top(t0));
                assert(seqs_issued(s) =~= seqs_issued(q));
            }
            assert(t[t.len() - 1] == (seq, cid));
            assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: a, cid: b, .. } ==> t.contains((a, b))) by {
                if i < q.len() {
                    if let SpecFrame::NewConnectionId { seq: a, cid: b, .. } = s[i].f {
                        assert(q[i] == s[i]);
                        let x = choose|x: int| 0 <= x < t0.len() && t0[x] == (a, b);
                        assert(t[x] == (a, b));
                    }
                }
            }
        } else {
            lemma_issued(q);
            assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: a, cid: b, .. } ==> t.contains((a, b))) by {
                if i < q.len() {
                    assert(q[i] == s[i]);
                }
            }
        }
    }
}

/// The frame after `s`.
proof fn lemma_id_numbered(s: Seq<Fr>, f: SpecFrame)
    requires
        f is NewConnectionId,
        ids_in_step(ids_of(bare(s).push(f))),
    ensures
        id_numbered(s, f->NewConnectionId_seq, f->NewConnectionId_cid),
{
    let (seq, cid) = (f->NewConnectionId_seq, f->NewConnectionId_cid);
    let (t0, t) = (ids_of(bare(s)), ids_of(bare(s).push(f)));
    assert(bare(s).push(f).drop_last() =~= bare(s));
    assert(t == t0.push((seq, cid)));
    assert(t.drop_last() =~= t0);
    lemma_issued(s);
    lemma_step_ids(t);
    let e = t.len() - 1;
    assert(t[e] == (seq, cid));
    if t0.contains((seq, cid)) {
        let x = choose|x: int| 0 <= x < t0.len() && t0[x] == (seq, cid);
        lemma_step_ids(t0);
        assert(t0[x].0 <= ids_top(t0));
    }
    assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. } ==> q == seq
        ==> d == cid) by {
        if let SpecFrame::NewConnectionId { seq: q, cid: d, .. } = s[i].f {
            let x = choose|x: int| 0 <= x < t0.len() && t0[x] == (q, d);
            assert(t[x] == (q, d));
        }
    }
}

/// Of a life whose datagrams are in step.
#[verifier::spinoff_prover]
pub proof fn lemma_life_numbered(h: Seq<Ev>, l: Life)
    requires
        in_step(sents(l.acts)),
    ensures
        ids_numbered(h, l),
{
    reveal(in_step);
    lemma_acts_flat(h, l.acts);
    let all = bare(frames_out(h, l.acts));
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_numbered(
        h,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, .. } = l.acts[n] {
            let (a, now, to) = (l.acts.take(n), ev_now(h[at]), ev_peer(h[at]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies ((#[trigger] fr_at(ps, j, i)).f matches
                SpecFrame::NewConnectionId { seq, cid, .. } ==> id_numbered(sent_before(h, a, now, to, ps, j, i), seq, cid)) by {
                let f = ps[j].frames[i];
                if f is NewConnectionId {
                    let s = sent_before(h, a, now, to, ps, j, i);
                    lemma_sent_place(h, l.acts, n, j, i);
                    let p = bare(s).push(f);
                    assert(all =~= p + all.skip(p.len() as int));
                    lemma_step_prefix(p, all.skip(p.len() as int));
                    lemma_id_numbered(s, f);
                }
            }
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// After a transmit, the log of its slot is in step.
#[verifier::spinoff_prover]
proof fn lemma_slot_issued(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        in_step(sent_log(new.slots[slot].q)),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let q = new.slots[slot].q;
    assert(chain.last() == chain[k + 1]);
    assert(ids_logged(q.h3s.conn)) by {
        reveal(transmit_step);
        if k > 0 && chain[k + 1] == chain[k] {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k - 1));
        } else {
            assert(transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()));
        }
    }
    reveal(ids_logged);
    reveal(in_step);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
    lemma_log_flat(q.h3s.conn.out_log);
}

pub open spec fn lives_issued(ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> in_step(sents((#[trigger] ls[j]).acts))
}

/// One unit: a transmit leaves the slot's life with its connection's log, any other sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_unit_issued(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_issued(r.0.ls),
    ensures
        lives_issued(led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    let (ls, w2) = (r.0.ls, led_next(old, u, new, p, r).0);
    if u is Transmit {
        let c = u->Transmit_slot;
        lemma_transmit_acts(old, u, new, p, r);
        lemma_slot_issued(old, c, u->Transmit_now, new);
        crate::lifted::lemma_sent_step(old, u, new, p, r);
        lemma_slot_log(old, u, new, p, r);
        assert forall|j: int| 0 <= j < w2.ls.len() implies in_step(sents((#[trigger] w2.ls[j]).acts)) by {
            if j != r.0.who[c] {
                assert(in_step(sents(ls[j].acts)));
            }
        }
    } else {
        lemma_unit_silent(old, u, new, r.0);
        let w1 = acts_next(old, u, new, r.0);
        assert(w2.ls.len() == w1.ls.len() && forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).acts == w1.ls[j].acts) by {
            reveal(led_next);
        }
        assert forall|j: int| 0 <= j < w2.ls.len() implies in_step(sents((#[trigger] w2.ls[j]).acts)) by {
            assert(sents(w1.ls[j].acts) == sents(w2.ls[j].acts));
            if j < ls.len() {
                assert(in_step(sents(ls[j].acts)));
            } else {
                assert(sents(w1.ls[j].acts) =~= Seq::<Seq<SpecOutPacket>>::empty());
                reveal(in_step);
            }
        }
    }
}

/// The life of a transmit's slot sent what the connection logged.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_log(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        unit_ok(old, u, new),
        sends_told(new, led_next(old, u, new, p, r).0),
    ensures
        sents(led_next(old, u, new, p, r).0.ls[r.0.who[u->Transmit_slot]].acts) == sent_log(new.slots[u->Transmit_slot].q),
{
    let (w2, c) = (led_next(old, u, new, p, r).0, u->Transmit_slot);
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
    assert(w2.who.contains_key(c) && w2.who[c] == r.0.who[c]) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, r.0);
        reveal(moved_next);
    }
    assert(new.slots.contains_key(c));
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_issued_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_issued(led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_issued_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        lemma_unit_issued(h, cfg, run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i));
    }
}

} // verus!

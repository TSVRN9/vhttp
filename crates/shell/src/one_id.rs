//! A life gives no connection ID under two numbers, nor again the one that its long headers and its parameters name as number 0 (master
//! clause B10, `frame_ok` of a NEW_CONNECTION_ID; RFC 9000 §5.1, §19.15): all its packets take their IDs from one list with no repeats,
//! the IDs its connection drew (`quic::conn::packet_drawn`, `issued::ids_differ`), and the parameters name the first (`sourced.rs`).
//! docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::bare;
use crate::draws::*;
use crate::drawn::*;
use crate::exact::*;
use crate::h3_run::{acts_before, *};
use crate::heard_step::*;
use crate::id_nums::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::sourced::{conn_sourced, lemma_sourced_upto, sourced};
use crate::strip::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{frame_drawn, packet_drawn, sent_frames};
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tp::tp_source;
#[cfg(verus_keep_ghost)]
use quictls::drawn::draws_of;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Every packet of the acts `a` takes its connection IDs from the list `g`, by number.
#[verifier::opaque]
pub open spec fn given_from(a: Seq<Act>, g: Seq<Seq<u8>>) -> bool {
    forall|i: int, k: int| #![trigger a[i]->Sent_ps[k]]
        0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() ==> packet_drawn(g, a[i]->Sent_ps[k])
}

/// `g` is the list of the life's IDs: no two are the same, and its parameters name the first.
#[verifier::opaque]
pub open spec fn lists(l: Life, g: Seq<Seq<u8>>) -> bool {
    &&& g.no_duplicates()
    &&& g.len() > 0
    &&& given_from(l.acts, g)
    &&& forall|c: Seq<u8>| #[trigger] tp_source(l.tp, c) ==> c == g[0]
}

pub open spec fn one_list(l: Life) -> bool {
    exists|g: Seq<Seq<u8>>| #[trigger] lists(l, g)
}

/// A NEW_CONNECTION_ID frame, sent after the acts `a` and the frames `s`, names one ID, no other number's.
pub open spec fn frame_single(h: Seq<Ev>, l: Life, a: Seq<Act>, s: Seq<Fr>, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> {
        &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. }
            ==> (q == seq) == (d == cid))
        &&& seq > 0 ==> !our_id(h, a, 0, cid) && !names_id(l.tp, cid)
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

#[verifier::opaque]
pub open spec fn ids_listed(s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> given_from(w.ls[w.who[c]].acts, draws_of(s.slots[c].q))
    &&& forall|j: int| 0 <= j < w.ls.len() ==> one_list(#[trigger] w.ls[j])
}

/// A longer list gives what a shorter one gave.
proof fn lemma_given_more(a: Seq<Act>, g: Seq<Seq<u8>>, g2: Seq<Seq<u8>>)
    requires
        given_from(a, g),
        0 < g.len() <= g2.len(),
        forall|n: int| 0 <= n < g.len() ==> #[trigger] g2[n] == g[n],
    ensures
        given_from(a, g2),
{
    reveal(given_from);
    assert forall|i: int, k: int| #![trigger a[i]->Sent_ps[k]] 0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() implies packet_drawn(
        g2,
        a[i]->Sent_ps[k],
    ) by {
        let p = a[i]->Sent_ps[k];
        assert(packet_drawn(g, p));
        assert forall|x: int| 0 <= x < p.frames.len() implies frame_drawn(g2, #[trigger] p.frames[x]) by {
            assert(frame_drawn(g, p.frames[x]));
        }
    }
}

/// The IDs a connection drew stay, over a unit.
#[verifier::spinoff_prover]
proof fn lemma_draws_stay(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), c: ConnId)
    requires
        unit_turn(old, u),
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
        old.hist.len() > 0 && old.hist[0] is Start,
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        draws_of(old.slots[c].q).len() <= draws_of(new.slots[c].q).len(),
        forall|n: int| 0 <= n < draws_of(old.slots[c].q).len() ==> #[trigger] draws_of(new.slots[c].q)[n] == draws_of(old.slots[c].q)[n],
{
    let (e, off) = lemma_unit_issued(old, u, new, at);
    reveal(issued_more);
}

/// A datagram that a unit added to a life takes its IDs from the list its connection had before.
#[verifier::spinoff_prover]
proof fn lemma_sent_given(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int) -> (c: ConnId)
    requires
        unit_turn(old, u),
        step_known(old, u, new, w, g),
        slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Sent,
    ensures
        g.who.contains_key(c) && g.who[c] == j && old.slots.contains_key(c),
        forall|k: int| 0 <= k < g.ls[j].acts[n]->Sent_ps.len() ==> packet_drawn(draws_of(old.slots[c].q), #[trigger] g.ls[j].acts[n]->Sent_ps[k]),
{
    reveal(step_known);
    let (c, x) = lemma_sent_by(old, u, new, w, g, j, n);
    lemma_sent_drawn(old, c, u->Transmit_now, new);
    let ps = g.ls[j].acts[n]->Sent_ps;
    assert forall|k: int| 0 <= k < ps.len() implies packet_drawn(draws_of(old.slots[c].q), #[trigger] ps[k]) by {
        assert(packet_drawn(draws_of(old.slots[c].q), sent_log(new.slots[c].q)[x][k]));
    }
    c
}

/// The acts of a life after a unit: those before it, and the unit's.
#[verifier::spinoff_prover]
proof fn lemma_life_given(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, at: (int, int), c: ConnId)
    requires
        unit_turn(old, u),
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
        old.hist.len() > 0 && old.hist[0] is Start,
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> conn_sourced(old.slots[c].q),
        step_known(old, u, new, w, g),
        world_ok(old, w),
        world_ok(new, g),
        grows(w.ls, g.ls),
        ids_listed(old, w),
        slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
        g.who.contains_key(c),
    ensures
        given_from(g.ls[g.who[c]].acts, draws_of(new.slots[c].q)),
{
    let j = g.who[c];
    let m = g.ls[j];
    assert(if w.who.contains_key(c) { j == w.who[c] } else { j >= w.ls.len() }) by {
        reveal(step_known);
        lemma_world_facts(old, u, new, w, acts_next(old, u, new, w));
        reveal(filled_from);
        lemma_who_on(w, acts_next(old, u, new, w), c);
    }
    if w.who.contains_key(c) {
        lemma_draws_stay(old, u, new, at, c);
        let (l, d) = (w.ls[j], draws_of(old.slots[c].q));
        assert(given_from(l.acts, d)) by { reveal(ids_listed) }
        assert(life_grows(l, m));
        assert(given_from(m.acts, d)) by {
            reveal(given_from);
            assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
                0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies packet_drawn(d, m.acts[i]->Sent_ps[k]) by {
                if i < l.acts.len() {
                    assert(m.acts.take(l.acts.len() as int)[i] == m.acts[i]);
                    let _ = l.acts[i]->Sent_ps[k];
                } else {
                    let e = lemma_sent_given(old, u, new, w, g, j, i);
                    assert(e == c);
                }
            }
        }
        lemma_given_more(m.acts, d, draws_of(new.slots[c].q));
    } else {
        reveal(given_from);
        assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
            0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies packet_drawn(
            draws_of(new.slots[c].q),
            m.acts[i]->Sent_ps[k],
        ) by {
            let e = lemma_sent_given(old, u, new, w, g, j, i);
            assert(e == c);
        }
    }
}

/// A life that no connection leads any more sent nothing in the unit.
#[verifier::spinoff_prover]
proof fn lemma_left_list(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int)
    requires
        unit_turn(old, u),
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        ids_listed(old, w),
        slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
        0 <= j < g.ls.len(),
        forall|c: ConnId| #[trigger] g.who.contains_key(c) ==> g.who[c] != j,
    ensures
        one_list(g.ls[j]),
{
    let m = g.ls[j];
    assert forall|i: int| acts_before(w, j).len() <= i < m.acts.len() implies !(#[trigger] m.acts[i] is Sent) by {
        if m.acts[i] is Sent {
            let e = lemma_sent_given(old, u, new, w, g, j, i);
        }
    }
    let d = if j < w.ls.len() {
        assert(one_list(w.ls[j])) by { reveal(ids_listed) }
        choose|d: Seq<Seq<u8>>| #[trigger] lists(w.ls[j], d)
    } else {
        seq![choose|c: Seq<u8>| tp_source(m.tp, c)]
    };
    assert(lists(m, d)) by {
        reveal(lists);
        reveal(given_from);
        if j < w.ls.len() {
            let l = w.ls[j];
            assert(life_grows(l, m));
            assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
                0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies packet_drawn(d, m.acts[i]->Sent_ps[k]) by {
                assert(m.acts.take(l.acts.len() as int)[i] == m.acts[i]);
                let _ = l.acts[i]->Sent_ps[k];
            }
        }
    }
}

/// One step of a run.
#[verifier::spinoff_prover]
proof fn lemma_step_listed(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, at: (int, int))
    requires
        unit_turn(old, u),
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
        old.hist.len() > 0 && old.hist[0] is Start,
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        forall|c: ConnId| #[trigger] new.slots.contains_key(c) ==> ids_differ(new.slots[c].q),
        sourced(old, w),
        sourced(new, g),
        step_known(old, u, new, w, g),
        world_ok(old, w),
        world_ok(new, g),
        grows(w.ls, g.ls),
        ids_listed(old, w),
        slots_drawn(old),
        old.hist.is_prefix_of(new.hist),
    ensures
        ids_listed(new, g),
{
    assert(forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> conn_sourced(old.slots[c].q)) by { reveal(sourced) }
    assert forall|c: ConnId| #[trigger] g.who.contains_key(c) implies given_from(g.ls[g.who[c]].acts, draws_of(new.slots[c].q)) by {
        lemma_life_given(old, u, new, w, g, at, c);
    }
    assert forall|j: int| 0 <= j < g.ls.len() implies one_list(#[trigger] g.ls[j]) by {
        if exists|c: ConnId| #[trigger] g.who.contains_key(c) && g.who[c] == j {
            let c = choose|c: ConnId| #[trigger] g.who.contains_key(c) && g.who[c] == j;
            let q = new.slots[c].q;
            assert(new.slots.contains_key(c));
            assert(conn_sourced(q)) by { reveal(sourced) }
            assert(g.ls[j].tp == q.tls.tp) by {
                reveal(step_known);
                lemma_known_at(new, g, c);
                reveal(known);
            }
            assert(lists(g.ls[j], draws_of(q))) by { reveal(lists) }
        } else {
            lemma_left_list(old, u, new, w, g, j);
        }
    }
    reveal(ids_listed);
}

#[verifier::spinoff_prover]
proof fn lemma_unit_listed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ids_listed(run[i], led_of(run, units, i).0),
    ensures
        ids_listed(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, i);
    lemma_step_known(h, cfg, run, units, i);
    lemma_sourced_upto(h, cfg, run, units, i);
    lemma_sourced_upto(h, cfg, run, units, i + 1);
    lemma_differ_at(h, cfg, run, units, i + 1);
    assert(unit_turn(run[i], units[i])) by {
        reveal(server_ok_run);
    }
    lemma_step_listed(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, place_of(run, units, i));
}

/// The IDs of each connection differ, at every view.
#[verifier::spinoff_prover]
proof fn lemma_differ_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) ==> ids_differ(run[k].slots[c].q),
{
    hide(server_ok_run);
    let r = led_of(run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    reveal(led_at);
    lemma_told_ids(run[k], r.0, r.2, drawn_to(run, units, k));
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_listed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        ids_listed(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        reveal(ids_listed);
    } else {
        lemma_listed_upto(h, cfg, run, units, k - 1);
        lemma_unit_listed(h, cfg, run, units, k - 1);
    }
}

/// Each life of a run has its list.
#[verifier::spinoff_prover]
pub proof fn lemma_one_lists(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        one_list(ls[j]),
{
    hide(server_ok_run);
    lemma_listed_upto(h, cfg, run, units, units.len() as int);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by { reveal(lives_are) }
    reveal(ids_listed);
}

/// ... and with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_list_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        one_list(l),
    ensures
        one_list(m),
{
    let g = choose|g: Seq<Seq<u8>>| #[trigger] lists(l, g);
    assert(lists(m, g)) by {
        reveal(lists);
        reveal(given_from);
        assert(l.tp == m.tp) by { reveal(same_life) }
        assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
            0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies packet_drawn(g, m.acts[i]->Sent_ps[k]) by {
            let n = crate::blind::lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let _ = l.acts[n]->Sent_ps[k];
        }
    }
}

// =====================================================================================================================
// Of one frame
// =====================================================================================================================

/// The frames of the packets given from `g` are.
proof fn lemma_packets_frames(ps: Seq<SpecOutPacket>, g: Seq<Seq<u8>>)
    requires
        forall|k: int| 0 <= k < ps.len() ==> packet_drawn(g, #[trigger] ps[k]),
    ensures
        forall|x: int| 0 <= x < sent_frames(ps).len() ==> frame_drawn(g, #[trigger] sent_frames(ps)[x]),
    decreases ps.len(),
{
    if ps.len() > 0 {
        assert forall|k: int| 0 <= k < ps.drop_last().len() implies packet_drawn(g, #[trigger] ps.drop_last()[k]) by {
            assert(ps.drop_last()[k] == ps[k]);
        }
        lemma_packets_frames(ps.drop_last(), g);
        let p = ps[ps.len() - 1];
        assert(packet_drawn(g, p));
        let b = sent_frames(ps.drop_last());
        assert(sent_frames(ps) == b + p.frames);
        assert forall|x: int| 0 <= x < sent_frames(ps).len() implies frame_drawn(g, #[trigger] sent_frames(ps)[x]) by {
            if x < b.len() {
                assert(frame_drawn(g, b[x]));
            } else {
                assert(frame_drawn(g, p.frames[x - b.len()]));
            }
        }
    }
}

proof fn lemma_flat_given(a: Seq<Act>, g: Seq<Seq<u8>>)
    requires
        given_from(a, g),
    ensures
        forall|x: int| 0 <= x < flat(sents(a)).len() ==> frame_drawn(g, #[trigger] flat(sents(a))[x]),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        reveal(given_from);
        assert forall|i: int, k: int| #![trigger b[i]->Sent_ps[k]] 0 <= i < b.len() && b[i] is Sent && 0 <= k < b[i]->Sent_ps.len() implies packet_drawn(
            g,
            b[i]->Sent_ps[k],
        ) by {
            let _ = a[i]->Sent_ps[k];
        }
        lemma_flat_given(b, g);
        if let Act::Sent { ps, .. } = a.last() {
            assert forall|k: int| 0 <= k < ps.len() implies packet_drawn(g, #[trigger] ps[k]) by {
                let _ = a[a.len() - 1]->Sent_ps[k];
            }
            lemma_packets_frames(ps, g);
            assert(sents(a).drop_last() =~= sents(b));
            let (x0, y) = (flat(sents(b)), sent_frames(ps));
            assert(flat(sents(a)) == x0 + y);
            assert forall|x: int| 0 <= x < flat(sents(a)).len() implies frame_drawn(g, #[trigger] flat(sents(a))[x]) by {
                if x < x0.len() {
                    assert(frame_drawn(g, x0[x]));
                } else {
                    assert(frame_drawn(g, y[x - x0.len()]));
                }
            }
        }
    }
}

/// Frame `i` of packet `j` of act `n`.
#[verifier::spinoff_prover]
pub proof fn lemma_single_frame(h: Seq<Ev>, l: Life, n: int, j: int, i: int)
    requires
        one_list(l),
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len(),
    ensures
        l.acts[n] matches Act::Sent { at, ps, .. } ==> frame_single(h, l, l.acts.take(n), sent_before(h, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, i), ps[j].frames[i]),
{
    let g = choose|g: Seq<Seq<u8>>| #[trigger] lists(l, g);
    reveal(lists);
    if let Act::Sent { at, ps, .. } = l.acts[n] {
        let (a, f) = (l.acts.take(n), ps[j].frames[i]);
        let s = sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i);
        if let SpecFrame::NewConnectionId { seq, cid, .. } = f {
            let all = bare(frames_out(h, l.acts));
            lemma_sent_place(h, l.acts, n, j, i);
            lemma_acts_flat(h, l.acts);
            lemma_flat_given(l.acts, g);
            let p = bare(s).push(f);
            assert(p[s.len() as int] == all[s.len() as int]);
            assert(frame_drawn(g, all[s.len() as int]));
            assert forall|x: int| 0 <= x < s.len() implies ((#[trigger] s[x]).f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. }
                ==> (q == seq) == (d == cid)) by {
                assert(p[x] == s[x].f && p[x] == all[x]);
                assert(frame_drawn(g, all[x]));
            }
            if seq > 0 {
                assert(g[0] != cid);
                if our_id(h, a, 0, cid) {
                    lemma_not_first(h, l, a, n, g, cid);
                }
                if names_id(l.tp, cid) {
                    assert(tp_source(l.tp, cid));
                }
            }
        }
    }
}

/// Number 0 of the acts is the list's first.
#[verifier::spinoff_prover]
proof fn lemma_not_first(h: Seq<Ev>, l: Life, a: Seq<Act>, n: int, g: Seq<Seq<u8>>, c: Seq<u8>)
    requires
        given_from(l.acts, g),
        0 <= n <= l.acts.len(),
        a == l.acts.take(n),
        our_id(h, a, 0, c),
    ensures
        c == g[0],
{
    if exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c;
        reveal(given_from);
        assert(packet_drawn(g, l.acts[i]->Sent_ps[j]));
    } else {
        let x = choose|x: int| 0 <= x < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[x]).f matches SpecFrame::NewConnectionId { seq, cid, .. }
            && seq == 0 && cid == c);
        assert(given_from(a, g)) by {
            reveal(given_from);
            assert forall|i: int, k: int| #![trigger a[i]->Sent_ps[k]] 0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() implies packet_drawn(
                g,
                a[i]->Sent_ps[k],
            ) by {
                let _ = l.acts[i]->Sent_ps[k];
            }
        }
        lemma_acts_flat(h, a);
        lemma_flat_given(a, g);
        assert(bare(frames_out(h, a))[x] == frames_out(h, a)[x].f);
        assert(frame_drawn(g, flat(sents(a))[x]));
    }
}

} // verus!

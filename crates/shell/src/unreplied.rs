//! No life replies on a request that it ever reset with H3_REQUEST_REJECTED (`master::resets_unreplied`; RFC 9114 §4.1.1). An open connection
//! has each such reset on record, and h3 wrote nothing on its stream (`quic::h3s_rejects`), so its life has no reply there; one that has ended
//! replies no more, and sends nothing but its close. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::h3_run::{acts_before, *};
use crate::h3_told::{lemma_moved, said_on};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::{lemma_one_sent, lemma_sent_place};
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_rejects::{frame_unsaid, packets_unsaid};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// `resets_unreplied` of the acts `a`, by the packets of their datagrams.
#[verifier::opaque]
pub open spec fn apart(a: Seq<Act>) -> bool {
    forall|x: int| 0 <= x < sents(a).len() ==> unreplied(a, #[trigger] sents(a)[x])
}

/// Every life of `ls` is so.
#[verifier::opaque]
pub open spec fn all_apart(ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> apart((#[trigger] ls[j]).acts)
}

/// Every stream that `a` replied on has something written on it by `em`.
pub open spec fn replies_written(a: Seq<Act>, em: spec_fn(u64) -> Seq<u8>) -> bool {
    forall|id: u64| #[trigger] was_replied(a, id) ==> em(id).len() > 0
}

/// The replies of an open connection's life are what its HTTP/3 wrote.
proof fn lemma_written(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        h3_at(a, q),
        reads_well(h, a),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        replies_written(a, q.h3s.emitted),
{
    reveal(h3_at);
    reveal(reads_well);
    lemma_out_of(q);
    assert forall|id: u64| #[trigger] was_replied(a, id) implies (q.h3s.emitted)(id).len() > 0 by {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id });
        assert(read_well(h, a, i));
        assert(says_of(a, q, id));
    }
}

proof fn lemma_unsaid_unreplied(a: Seq<Act>, em: spec_fn(u64) -> Seq<u8>, ps: Seq<SpecOutPacket>)
    requires
        replies_written(a, em),
        packets_unsaid(em, ps),
    ensures
        unreplied(a, ps),
{
    reveal(unreplied);
    reveal(packets_unsaid);
    assert forall|k: int, n: int| 0 <= k < ps.len() && 0 <= n < ps[k].frames.len() implies ((#[trigger] ps[k].frames[n]) matches SpecFrame::ResetStream { stream_id, error_code, .. }
        ==> error_code == h3::codes::H3_REQUEST_REJECTED ==> !was_replied(a, stream_id)) by {
        assert(frame_unsaid(em, ps[k].frames[n]));
    }
}

/// With no reply more, what was sent stays so.
proof fn lemma_unreplied_as(a: Seq<Act>, b: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        unreplied(a, ps),
        forall|id: u64| #[trigger] was_replied(b, id) ==> was_replied(a, id),
    ensures
        unreplied(b, ps),
{
    reveal(unreplied);
}

/// The life of a connection that is open.
proof fn lemma_open_apart(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        h3_at(a, q),
        reads_well(h, a),
        held(q),
        q.h3s.conn.v_phase_spec() is Open,
        sents(a) == sent_log(q),
    ensures
        apart(a),
{
    reveal(apart);
    reveal(held);
    lemma_written(h, a, q);
    assert forall|x: int| 0 <= x < sents(a).len() implies unreplied(a, #[trigger] sents(a)[x]) by {
        quic::h3s_rejects::lemma_unsaid_log(q.h3s.conn, q.h3s.emitted, x);
        lemma_unsaid_unreplied(a, q.h3s.emitted, sents(a)[x]);
    }
}

/// What the first `j` sends of a transmit unit add.
proof fn lemma_chain_unsaid(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        0 <= j <= paths.len(),
    ensures
        chain[j].h3s.emitted == chain[0].h3s.emitted,
        sent_log(chain[0]).len() <= sent_log(chain[j]).len(),
        forall|x: int| 0 <= x < sent_log(chain[0]).len() ==> sent_log(chain[j])[x] == sent_log(chain[0])[x],
        forall|x: int| sent_log(chain[0]).len() <= x < sent_log(chain[j]).len() ==> packets_unsaid(chain[0].h3s.emitted, #[trigger] sent_log(chain[j])[x]),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_unsaid(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        let out = new.hist[n0 + i]->Sent_bytes;
        let d = lemma_one_sent(chain[i], now, chain[i + 1], Some(paths[i]), out);
        quictls::api_spec::qs_step::lemma_step_unsaid(chain[i], now, chain[i + 1], paths[i], out);
        assert(sent_log(chain[j]).last() == chain[j].h3s.conn.v_out_log().last().packets);
    }
}

proof fn lemma_transmit_unsaid(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        ({
            let (s, t) = (sent_log(old.slots[slot].q), sent_log(new.slots[slot].q));
            &&& s.len() <= t.len()
            &&& forall|x: int| 0 <= x < s.len() ==> t[x] == s[x]
            &&& forall|x: int| s.len() <= x < t.len() ==> packets_unsaid(old.slots[slot].q.h3s.emitted, #[trigger] t[x])
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_unsaid(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        let _ = lemma_one_sent(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// The life of the connection a transmit unit sent on: its acts were `a`, and are `b`.
proof fn lemma_sent_apart(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, a: Seq<Act>, b: Seq<Act>)
    requires
        sent_ok(old, slot, now, new),
        h3_at(a, old.slots[slot].q),
        reads_well(old.hist, a),
        apart(a),
        unsaid(a, b),
        sents(a) == sent_log(old.slots[slot].q),
        sents(b) == sent_log(new.slots[slot].q),
    ensures
        apart(b),
{
    let q = old.slots[slot].q;
    lemma_transmit_unsaid(old, slot, now, new);
    reveal(apart);
    assert forall|id: u64| #[trigger] was_replied(b, id) implies was_replied(a, id) by {
        lemma_unsaid_read(a, b, id);
    }
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_written(old.hist, a, q);
    } else {
        crate::over::lemma_transmit_closes(old, slot, now, new);
    }
    assert forall|x: int| 0 <= x < sents(b).len() implies unreplied(b, #[trigger] sents(b)[x]) by {
        let ps = sents(b)[x];
        if x < sents(a).len() {
            assert(ps == sents(a)[x]);
            assert(unreplied(a, ps));
        } else if q.h3s.conn.v_phase_spec() is Open {
            lemma_unsaid_unreplied(a, q.h3s.emitted, ps);
        } else {
            assert(only_closes(ps));
            assert(unreplied(a, ps)) by { reveal(unreplied) }
        }
        lemma_unreplied_as(a, b, ps);
    }
}

/// A life that sent nothing more and replied no more.
proof fn lemma_still_apart(a: Seq<Act>, b: Seq<Act>)
    requires
        apart(a),
        sents(b) == sents(a),
        forall|id: u64| #[trigger] was_replied(b, id) ==> was_replied(a, id),
    ensures
        apart(b),
{
    reveal(apart);
    assert forall|x: int| 0 <= x < sents(b).len() implies unreplied(b, #[trigger] sents(b)[x]) by {
        lemma_unreplied_as(a, b, sents(a)[x]);
    }
}

/// A connection that the unit left ended replied nothing.
proof fn lemma_ended_said(p: Option<SpecQuicServer>, q: SpecQuicServer, b: Seq<Act>, at: Option<(int, Seq<u8>)>, id: u64)
    requires
        !(q.h3s.conn.v_phase_spec() is Open),
        was_replied(b + said_acts(p, q, b, at), id),
    ensures
        was_replied(b, id),
{
    let xs = said_acts(p, q, b, at);
    crate::h3_told::lemma_reads_kind(read_last(p, q), b, all_ids());
    let i = choose|i: int| 0 <= i < (b + xs).len() && #[trigger] (b + xs)[i] == (Act::Reply { id });
    if i >= b.len() {
        assert(xs[i - b.len()] == (Act::Reply { id }));
    }
    assert(b[i] == (Act::Reply { id }));
}

/// Life `j` after a unit that is no transmit, if no open connection leads it.
#[verifier::spinoff_prover]
proof fn lemma_quiet_apart(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_ok(old, u, new),
        stepped(old, u, new),
        worlds_on(old, u, new, w, w2),
        h3_told(old, w),
        all_apart(w.ls),
        !(u is Transmit),
        0 <= j < w2.ls.len(),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j ==> !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        apart(w2.ls[j].acts),
{
    let a = acts_before(w, j);
    lemma_before_well(old, w, j);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    let z = w2.ls[j].acts;
    assert(sents(z) == sents(a)) by {
        reveal(worlds_on);
        crate::numbers::lemma_unit_silent(old, u, new, w);
    }
    assert(apart(a)) by {
        reveal(all_apart);
        reveal(apart);
    }
    assert forall|id: u64| #[trigger] was_replied(z, id) implies was_replied(a, id) by {
        lemma_unsaid_read(a, b, id);
        assert(z == b || exists|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && z == b + said_acts(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new))) by {
            reveal(worlds_on);
            lemma_life_said(old, u, new, w, w2, j);
        }
        if z != b {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && z == b + said_acts(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new));
            lemma_ended_said(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new), id);
        }
    }
    lemma_still_apart(a, z);
}

/// Life `j` after a transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_apart(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_ok(old, Unit::Transmit { slot, now }, new),
        stepped(old, Unit::Transmit { slot, now }, new),
        worlds_on(old, Unit::Transmit { slot, now }, new, w, w2),
        h3_told(old, w),
        logs_ok(old, w),
        logs_ok(new, w2),
        all_apart(w.ls),
        0 <= j < w2.ls.len(),
    ensures
        apart(w2.ls[j].acts),
{
    let u = Unit::Transmit { slot, now };
    assert(sent_ok(old, slot, now, new));
    lemma_before_well(old, w, j);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    assert(w2 == moved_next(old, u, new, w) && world_ok(old, w)) by {
        reveal(worlds_on);
        lemma_moved(old, u, new, w);
    }
    assert(w.who.contains_key(slot)) by {
        assert(old.slots.dom().contains(slot));
        assert(w.who.dom().contains(slot));
    }
    reveal(moved_next);
    assert(w2.who == w.who && w2.ls.len() == w.ls.len());
    assert(apart(w.ls[j].acts)) by { reveal(all_apart) }
    if w.who[slot] == j {
        assert(h3_at(w.ls[w.who[slot]].acts, old.slots[slot].q)) by { reveal(h3_told) }
        lemma_sent_apart(old, slot, now, new, w.ls[j].acts, w2.ls[j].acts);
    } else {
        assert(w2.ls[j] == w.ls[j]);
    }
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_apart(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        stepped(old, u, new),
        conns_on(old, u, new),
        worlds_on(old, u, new, w, w2),
        h3_told(old, w),
        h3_told(new, w2),
        logs_ok(old, w),
        logs_ok(new, w2),
        all_apart(w.ls),
    ensures
        all_apart(w2.ls),
{
    assert forall|j: int| 0 <= j < w2.ls.len() implies apart((#[trigger] w2.ls[j]).acts) by {
        if let Unit::Transmit { slot, now } = u {
            lemma_transmit_apart(old, slot, now, new, w, w2, j);
        } else if exists|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open;
            assert(new.slots.contains_key(c)) by {
                reveal(worlds_on);
                lemma_who_in(new, w2, c);
            }
            lemma_conns_at(old, u, new, c);
            assert(h3_at(w2.ls[w2.who[c]].acts, new.slots[c].q) && reads_well(new.hist, w2.ls[j].acts)) by { reveal(h3_told) }
            assert(sents(w2.ls[w2.who[c]].acts) == sent_log(new.slots[c].q));
            lemma_open_apart(new.hist, w2.ls[j].acts, new.slots[c].q);
        } else {
            lemma_quiet_apart(old, u, new, w, w2, j);
        }
    }
    reveal(all_apart);
}

/// `h3_told` of lives with the same acts.
proof fn lemma_told_as(s: SpecServer, z: World, w: World)
    requires
        h3_told(s, z),
        world_ok(s, w),
        w.who == z.who,
        w.ls.len() == z.ls.len(),
        forall|j: int| 0 <= j < z.ls.len() ==> (#[trigger] z.ls[j]).acts == w.ls[j].acts,
    ensures
        h3_told(s, w),
{
    reveal(h3_told);
    assert forall|j: int| 0 <= j < w.ls.len() implies reads_well(s.hist, (#[trigger] w.ls[j]).acts) by {
        assert(z.ls[j].acts == w.ls[j].acts);
    }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies h3_at(w.ls[w.who[c]].acts, s.slots[c].q) by {
        assert(z.who.contains_key(c));
        assert(z.ls[w.who[c]].acts == w.ls[w.who[c]].acts);
    }
}

/// The views `i` and `i + 1`, as one unit.
#[verifier::spinoff_prover]
proof fn lemma_views(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> (w2: World)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        ({
            let (w, z) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            &&& w2 == acts_next(run[i], units[i], run[i + 1], w)
            &&& w2.ls.len() == z.ls.len() && forall|j: int| 0 <= j < z.ls.len() ==> (#[trigger] z.ls[j]).acts == w2.ls[j].acts
            &&& h3_told(run[i], w) && h3_told(run[i + 1], w2)
            &&& logs_ok(run[i], w) && logs_ok(run[i + 1], w2)
            &&& unit_ok(run[i], units[i], run[i + 1])
        }),
{
    hide(server_ok_run);
    let (z, w2) = (led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0));
    lemma_h3_upto(h, cfg, run, units, i);
    lemma_h3_upto(h, cfg, run, units, i + 1);
    lemma_led_told(h, cfg, run, units, i);
    crate::begun::lemma_sends_at(h, cfg, run, units, i);
    assert(w2.who == z.who && w2.ls.len() == z.ls.len() && forall|j: int| 0 <= j < z.ls.len() ==> (#[trigger] z.ls[j]).acts == w2.ls[j].acts) by {
        reveal(led_next);
    }
    lemma_told_as(run[i + 1], z, w2);
    w2
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_apart_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_apart(led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(all_apart);
    } else {
        let i = k - 1;
        let w = led_of(run, units, i).0;
        lemma_apart_upto(h, cfg, run, units, i);
        lemma_step_facts(h, cfg, run, units, i);
        let w2 = lemma_views(h, cfg, run, units, i);
        lemma_unit_apart(run[i], units[i], run[i + 1], w, w2);
        reveal(all_apart);
    }
}

/// `resets_unreplied`.
pub proof fn lemma_lift_unreplied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        resets_unreplied(ls[j]),
{
    hide(server_ok_run);
    lemma_apart_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    reveal(all_apart);
    reveal(resets_unreplied);
    let a = ls[j].acts;
    assert(apart(a));
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Sent { ps, .. } ==> unreplied(a, ps)) by {
        if a[i] is Sent {
            lemma_sent_place(a, i);
            reveal(apart);
        }
    }
}

/// ... and of a life with loss recovery's acts in it.
#[verifier::spinoff_prover]
pub proof fn lemma_unreplied_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        crate::strip::same_life(l, m),
        resets_unreplied(l),
    ensures
        resets_unreplied(m),
{
    reveal(resets_unreplied);
    reveal(unreplied);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> unreplied(m.acts, ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = crate::blind::lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            assert(unreplied(l.acts, ps));
            assert forall|y: u64| #[trigger] was_replied(m.acts, y) implies was_replied(l.acts, y) by {
                reveal(crate::strip::same_life);
                crate::blind::lemma_blind_replied(m.acts, l.acts, y);
            }
        }
    }
}

} // verus!

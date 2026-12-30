//! What HTTP/3 read and answered, among the acts of the lives (`exact::said_next`): a unit's `Read` and `Reply` acts come after its
//! others, and leave all that those say as it was.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// A read of a stream, an answer to a request, or the client's Stateless Reset: what a unit ends with.
pub open spec fn is_said(x: Act) -> bool {
    x is Read || x is Reply || x is Reset
}

/// `m` is `l` with reads and answers after its acts.
pub open spec fn said_on(l: Life, m: Life) -> bool {
    &&& m == (Life { acts: m.acts, ..l })
    &&& l.acts.len() <= m.acts.len()
    &&& forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] m.acts[i] == l.acts[i]
    &&& forall|i: int| l.acts.len() <= i < m.acts.len() ==> is_said(#[trigger] m.acts[i])
}

/// The resets among the acts `a` from the `k`th on are by datagrams of the first `n` events.
pub open spec fn resets_by(n: int, a: Seq<Act>, k: int) -> bool {
    forall|i: int| k <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Reset { at } ==> 0 <= at < n)
}

/// The lives `b` are `a` with reads and answers after the acts of each.
pub open spec fn says(a: Seq<Life>, b: Seq<Life>) -> bool {
    a.len() == b.len() && forall|j: int| 0 <= j < b.len() ==> said_on(a[j], #[trigger] b[j])
}

pub proof fn lemma_reads_kind(r: ReadTo, a: Seq<Act>, x: int)
    ensures
        forall|i: int| 0 <= i < reads_to(r, a, x).len() ==> #[trigger] reads_to(r, a, x)[i] is Read,
    decreases x,
{
    if x > 0 {
        lemma_reads_kind(r, a, x - 1);
    }
}

pub proof fn lemma_replies_kind(q: SpecQuicServer, a: Seq<Act>, x: int)
    ensures
        forall|i: int| 0 <= i < replies_to(q, a, x).len() ==> #[trigger] replies_to(q, a, x)[i] is Reply,
    decreases x,
{
    if x > 0 {
        lemma_replies_kind(q, a, x - 1);
    }
}

pub proof fn lemma_said_kind(p: Option<SpecQuicServer>, q: SpecQuicServer, a: Seq<Act>, at: Option<(int, Seq<u8>)>)
    ensures
        forall|i: int| 0 <= i < said_acts(p, q, a, at).len() ==> is_said(#[trigger] said_acts(p, q, a, at)[i]),
{
    lemma_reads_kind(read_now(q), a, all_ids());
    lemma_reads_kind(read_last(p, q), a, all_ids());
    lemma_replies_kind(q, a, all_ids());
}

pub proof fn lemma_says(old: SpecServer, u: Unit, new: SpecServer, w: World)
    ensures
        says(w.ls, said_next(old, u, new, w).ls),
        u is Told ==> old.hist.len() <= new.hist.len() ==> forall|j: int| 0 <= j < w.ls.len() ==> resets_by(new.hist.len() as int, #[trigger] said_next(old, u, new, w).ls[j].acts, w.ls[j].acts.len() as int),
        !(u is Told) ==> forall|j: int| 0 <= j < w.ls.len() ==> resets_by(new.hist.len() as int, #[trigger] said_next(old, u, new, w).ls[j].acts, w.ls[j].acts.len() as int),
{
    let b = said_next(old, u, new, w).ls;
    assert forall|j: int| 0 <= j < b.len() implies said_on(w.ls[j], #[trigger] b[j]) && ((u is Told ==> old.hist.len() <= new.hist.len()) ==> resets_by(
        new.hist.len() as int, b[j].acts, w.ls[j].acts.len() as int)) by {
        if led(w, j) {
            let (p, q, a, at) = (conn_in(old, leader(w, j)), new.slots[leader(w, j)].q, w.ls[j].acts, taken_up(old, u, new));
            lemma_said_kind(p, q, a, at);
            lemma_reads_kind(read_now(q), a, all_ids());
            lemma_reads_kind(read_last(p, q), a, all_ids());
            lemma_replies_kind(q, a, all_ids());
        }
    }
}

/// The lives after a unit are those that its other acts leave, with what HTTP/3 read and answered.
pub proof fn lemma_moved(old: SpecServer, u: Unit, new: SpecServer, w: World)
    ensures
        ({
            let (a, b) = (moved_next(old, u, new, w), acts_next(old, u, new, w));
            &&& b.who == a.who && b.owner == a.owner
            &&& says(a.ls, b.ls)
            &&& u is Transmit || u is Observe ==> b == a
        }),
{
    reveal(acts_next);
    lemma_says(old, u, new, moved_next(old, u, new, w));
}

/// Reads and answers sent nothing.
pub proof fn lemma_said_sents(l: Life, m: Life)
    requires
        said_on(l, m),
    ensures
        sents(m.acts) == sents(l.acts),
{
    let n = l.acts.len() as int;
    let xs = m.acts.skip(n);
    assert(m.acts =~= l.acts + xs);
    assert forall|i: int| 0 <= i < xs.len() implies !(#[trigger] xs[i] is Sent) by {
        assert(is_said(m.acts[n + i]));
    }
    lemma_sents_none(xs);
    lemma_sents_more(l.acts, xs);
    assert(sents(l.acts) + Seq::<Seq<quic::datagram::SpecOutPacket>>::empty() =~= sents(l.acts));
}

/// One life.
proof fn lemma_said_life(h: Seq<Ev>, owner: Map<int, int>, l: Life, m: Life, j: int)
    requires
        ticks_ok(h, l),
        owns(h, owner, l, j),
        said_on(l, m),
        resets_by(h.len() as int, m.acts, l.acts.len() as int),
        m.acts.len() > l.acts.len() ==> !over(l),
    ensures
        ticks_ok(h, m),
        owns(h, owner, m, j),
        life_grows(l, m),
        over(m) == over(l),
        acts_idle(l.acts, m.acts),
        born(m) == born(l),
{
    let n = l.acts.len() as int;
    let xs = m.acts.skip(n);
    assert(m.acts =~= l.acts + xs);
    assert(more(l, xs) == m);
    assert forall|i: int| 0 <= i < xs.len() implies is_said(#[trigger] xs[i]) by {
        assert(is_said(m.acts[n + i]));
    }
    assert(h.take(h.len() as int) =~= h);
    if xs.len() > 0 {
        assert(is_said(xs.last()));
    }
    lemma_ticks_more(h, h, l, xs);
    lemma_idle_more(l.acts, xs);
    if xs.len() == 0 {
        assert(m.acts =~= l.acts);
    } else {
        assert(m.acts.last() == xs.last());
    }
    assert forall|i: int, at: int| 0 <= i < m.acts.len() && #[trigger] takes(m.acts[i], at) implies 0 <= at < h.len() && (m.acts[i] is Reset
        || owner.contains_key(at) && owner[at] == j) by {
        if i < n {
            assert(takes(l.acts[i], at));
        } else {
            assert(is_said(m.acts[i]));
        }
    }
}

proof fn lemma_said_world(s: SpecServer, w: World, w2: World)
    requires
        world_ok(s, w),
        w2.who == w.who,
        w2.owner == w.owner,
        says(w.ls, w2.ls),
        forall|j: int| 0 <= j < w.ls.len() && !led(w, j) ==> w2.ls[j] == #[trigger] w.ls[j],
        forall|j: int| 0 <= j < w.ls.len() ==> resets_by(s.hist.len() as int, #[trigger] w2.ls[j].acts, w.ls[j].acts.len() as int),
    ensures
        world_ok(s, w2),
        grows(w.ls, w2.ls),
        forall|j: int| 0 <= j < w.ls.len() ==> acts_idle(w.ls[j].acts, (#[trigger] w2.ls[j]).acts) && over(w2.ls[j]) == over(w.ls[j]) && born(w2.ls[j])
            == born(w.ls[j]),
{
    assert forall|j: int| #![trigger w2.ls[j]] 0 <= j < w.ls.len() implies ticks_ok(s.hist, w2.ls[j]) && owns(s.hist, w.owner, w2.ls[j], j) && life_grows(
        w.ls[j],
        w2.ls[j],
    ) && over(w2.ls[j]) == over(w.ls[j]) && acts_idle(w.ls[j].acts, w2.ls[j].acts) && born(w2.ls[j]) == born(w.ls[j]) by {
        assert(ticks_ok(s.hist, w.ls[j]) && owns(s.hist, w.owner, w.ls[j], j));
        assert(said_on(w.ls[j], w2.ls[j]) && resets_by(s.hist.len() as int, w2.ls[j].acts, w.ls[j].acts.len() as int));
        if led(w, j) {
            let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
            assert(!over(w.ls[w.who[c]]));
        }
        lemma_said_life(s.hist, w.owner, w.ls[j], w2.ls[j], j);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies over(#[trigger] w2.ls[j]) || led(w2, j) by {
        assert(over(w.ls[j]) || led(w, j));
        if led(w, j) {
            let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
            assert(w2.who.contains_key(c) && w2.who[c] == j);
        }
    }
}

/// Reads and answers leave what is told of the lives.
#[verifier::spinoff_prover]
proof fn lemma_told_said(s: SpecServer, w: World, w2: World)
    requires
        sends_told(s, w),
        w2.who == w.who,
        w2.owner == w.owner,
        says(w.ls, w2.ls),
        forall|j: int| 0 <= j < w.ls.len() && !led(w, j) ==> w2.ls[j] == #[trigger] w.ls[j],
        forall|j: int| 0 <= j < w.ls.len() ==> resets_by(s.hist.len() as int, #[trigger] w2.ls[j].acts, w.ls[j].acts.len() as int),
    ensures
        sends_told(s, w2),
        grows(w.ls, w2.ls),
        forall|j: int| 0 <= j < w.ls.len() ==> born(#[trigger] w2.ls[j]) == born(w.ls[j]) && sents(w2.ls[j].acts) == sents(w.ls[j].acts),
{
    lemma_said_world(s, w, w2);
    assert(s.hist.take(s.hist.len() as int) =~= s.hist);
    lemma_all_sent_more(s.hist, s.hist, s.cfg, w.ls, w2.ls);
    assert forall|j: int| 0 <= j < w.ls.len() implies sents((#[trigger] w2.ls[j]).acts) == sents(w.ls[j].acts) by {
        lemma_said_sents(w.ls[j], w2.ls[j]);
    }
    assert(logs_ok(s, w2)) by {
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies sents(w2.ls[w2.who[c]].acts) == sent_log(s.slots[c].q) by {
            assert(w.who.contains_key(c));
        }
    }
    lemma_heard_but(s, s, w, w2, -1);
}

/// From `w` to `w2` a unit, then to `w3` what HTTP/3 read and answered in it.
proof fn lemma_said_unit(old: SpecServer, new: SpecServer, w: World, w2: World, w3: World)
    requires
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        w3.who == w2.who,
        says(w2.ls, w3.ls),
        grows(w2.ls, w3.ls),
        forall|j: int| 0 <= j < w2.ls.len() ==> born(#[trigger] w3.ls[j]) == born(w2.ls[j]) && sents(w3.ls[j].acts) == sents(w2.ls[j].acts),
    ensures
        grows(w.ls, w3.ls),
        carried(w, w3),
        sends_new(old, new, w, w3),
{
    lemma_grows_trans(w.ls, w2.ls, w3.ls);
    assert forall|j: int| #![trigger w3.ls[j]] 0 <= j < w3.ls.len() implies (led(w3, j) == led(w2, j)) && said_on(w2.ls[j], w3.ls[j]) by {
        if led(w2, j) {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            assert(w3.who.contains_key(c) && w3.who[c] == j);
        }
        if led(w3, j) {
            let c = choose|c: ConnId| #[trigger] w3.who.contains_key(c) && w3.who[c] == j;
            assert(w2.who.contains_key(c) && w2.who[c] == j);
        }
    }
    assert forall|j: int, i: int| #![trigger w3.ls[j].acts[i]]
        0 <= j < w3.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < w3.ls[j].acts.len() implies (w3.ls[j].acts[i] matches
            Act::Sent { at, ps, .. } ==> old.hist.len() <= at && exists|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps) && w3.who.contains_key(c)
            && w3.who[c] == j) by {
        assert(said_on(w2.ls[j], w3.ls[j]));
        if i < w2.ls[j].acts.len() {
            assert(w3.ls[j].acts[i] == w2.ls[j].acts[i]);
        } else {
            assert(is_said(w3.ls[j].acts[i]));
        }
    }
    assert forall|c: ConnId| #[trigger] w3.who.contains_key(c) implies if w.who.contains_key(c) {
        w3.who[c] == w.who[c]
    } else {
        begun_as(old, w3.ls[w3.who[c]])
    } by {
        assert(w2.who.contains_key(c));
        let j = w2.who[c];
        assert(said_on(w2.ls[j], w3.ls[j]));
    }
}

/// One unit.
#[verifier::spinoff_prover]
pub proof fn lemma_told_unit(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() > 0 && old.hist[0] is Start,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, now } ==> acts_sent(old, slot, now, new, w, w2),
        w2 == acts_next(old, u, new, w),
{
    let m = lemma_told_moved(old, u, new, w);
    let w2 = acts_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    if !(u is Transmit || u is Observe) {
        reveal(acts_next);
        lemma_says(old, u, new, m);
        lemma_told_said(new, m, w2);
        lemma_said_unit(old, new, w, m, w2);
    }
    w2
}

} // verus!

//! The lives of a run, sent side (master clause B): over every run of the server there are lives (`lives.rs`) whose `Sent`
//! acts are, packet by packet, what each connection has sent (`v_out_log`), and every datagram of the history that was sent is
//! an act of one of them, a Version Negotiation packet, a Retry, or a Stateless Reset (`all_sent`).
#![allow(unused_imports)]
use vstd::imap::*;
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::sealed::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::opened::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::refusal::rfc_refusal;
#[cfg(verus_keep_ghost)]
use crate::recs::{addrs_grew, lemma_upto_now, lemma_upto_on, rec_upto, recs_told};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet};
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_answer, rfc_version_negotiation};
use h3::message::SpecResponse;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_late::late;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;

verus! {

/// The packets of the datagrams a life sent, in order.
pub open spec fn sents(a: Seq<Act>) -> Seq<Seq<SpecOutPacket>>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        match a.last() {
            Act::Sent { ps, .. } => sents(a.drop_last()).push(ps),
            _ => sents(a.drop_last()),
        }
    }
}

/// The packets of the datagrams connection `q` has sent, in order.
pub open spec fn sent_log(q: SpecQuicServer) -> Seq<Seq<SpecOutPacket>> {
    q.h3s.conn.v_out_log().map_values(|l: SpecOutDatagram| l.packets)
}

/// The life of every connection in the table has sent what the connection has.
pub open spec fn logs_ok(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> sents(w.ls[w.who[c]].acts) == sent_log(s.slots[c].q)
}

/// `h[at]` is an act of one of `ls`.
pub open spec fn taken(ls: Seq<Life>, at: int) -> bool {
    exists|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && takes(ls[j].acts[i], at)
}

/// `h[at]` answers the datagram before it with no connection: a Version Negotiation packet, a Retry, a refusing close, or a
/// Stateless Reset.
pub open spec fn stateless_at(h: Seq<Ev>, cfg: SpecConfig, at: int) -> bool {
    &&& at > 0 && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1])
    &&& {
        ||| rfc_version_negotiation(ev_data(h[at - 1])) == Some(ev_data(h[at]))
        ||| exists|c: Seq<u8>| #[trigger] retry_is(h[at - 1], h[at], cfg, c)
        ||| close_bytes(h, cfg, at)
        ||| reset_answers(h, cfg, at)
    }
}

/// `e` is the Retry with connection ID `c` to the client Initial `r`: a token only its address can use, no more bytes than came.
#[verifier::opaque]
pub open spec fn retry_is(r: Ev, e: Ev, cfg: SpecConfig, c: Seq<u8>) -> bool {
    let (dcid, scid, _) = initial_of(ev_data(r))->Some_0;
    let until = (retry_stamp(ev_now(e)) + retry_ttl_us()) as u64;
    &&& ev_data(e).len() <= ev_data(r).len()
    &&& c != dcid
    &&& ev_data(e) == rfc_retry_packet(scid, c, retry_token(cfg.retry_key, until, ev_peer(r).b@, dcid), dcid)
}

/// Every datagram sent is a life's or a stateless answer.
pub open spec fn all_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> taken(ls, at) || stateless_at(h, cfg, at)
}

/// `w` accounts for what `s` has sent.
pub open spec fn sends_told(s: SpecServer, w: World) -> bool {
    &&& world_ok(s, w)
    &&& logs_ok(s, w)
    &&& all_sent(s.hist, s.cfg, w.ls)
    &&& heard_ok(s, w)
}

/// From `w` to `w2`, one unit on: a slot leads the life it led, or a new one that wrote nothing yet; no life's `out`, `chals` or `ids` changed; and
/// one that no slot leads sent nothing.
pub open spec fn carried(w: World, w2: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> if w.who.contains_key(c) {
        w2.who[c] == w.who[c]
    } else {
        w2.who[c] >= w.ls.len()
    }
    &&& forall|j: int| 0 <= j < w2.ls.len() ==> if j < w.ls.len() {
        (#[trigger] w2.ls[j]).out == w.ls[j].out && w2.ls[j].chals == w.ls[j].chals && w2.ls[j].ids == w.ls[j].ids && (led(w2, j) || sents(w2.ls[j].acts) == sents(w.ls[j].acts))
    } else {
        w2.ls[j].out == Map::<u64, Seq<u8>>::empty() && w2.ls[j].chals == IMap::<(int, int), Addr>::empty() && w2.ls[j].ids
            == IMap::<u64, (int, int)>::empty() && led(w2, j)
    }
}

/// The datagrams that `w2`'s lives sent and `w`'s had not are ones after `old`'s history that a connection logged since `old`.
pub open spec fn sends_new(old: SpecServer, new: SpecServer, w: World, w2: World) -> bool {
    &&& forall|j: int, i: int| #![trigger w2.ls[j].acts[i]]
        0 <= j < w2.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < w2.ls[j].acts.len() ==> (w2.ls[j].acts[i] matches
            Act::Sent { at, ps, .. } ==> old.hist.len() <= at && exists|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c)
            && w2.who[c] == j)
    &&& forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> if w.who.contains_key(c) {
        w2.who[c] == w.who[c]
    } else {
        begun_as(old, w2.ls[w2.who[c]])
    }
}

/// Life `l` began in the step from `old`.
pub open spec fn begun_as(old: SpecServer, l: Life) -> bool {
    l.acts.len() > 0 && born(l) == old.hist.len()
}

/// `ps` are the packets of the `m`th datagram connection `c` sent, none of `old`'s, and `at` is where in the history.
pub open spec fn logged_since(old: SpecServer, new: SpecServer, c: ConnId, m: int, at: int, ps: Seq<SpecOutPacket>) -> bool {
    &&& old.slots.contains_key(c) && new.slots.contains_key(c)
    &&& sent_log(old.slots[c].q).len() <= m < sent_log(new.slots[c].q).len()
    &&& at == old.hist.len() + m - sent_log(old.slots[c].q).len()
    &&& ps == sent_log(new.slots[c].q)[m]
}

/// No connection's log moved: not its packets, nor the paths its datagrams went by.
pub open spec fn logs_same(old: SpecServer, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> new.slots[c].q.h3s.conn.v_out_log()
        == old.slots[c].q.h3s.conn.v_out_log()
}

pub proof fn lemma_sents_more(a: Seq<Act>, xs: Seq<Act>)
    ensures
        sents(a + xs) == sents(a) + sents(xs),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(a + xs =~= a);
        assert(sents(a) + sents(xs) =~= sents(a));
    } else {
        assert((a + xs).drop_last() =~= a + xs.drop_last());
        assert((a + xs).last() == xs.last());
        lemma_sents_more(a, xs.drop_last());
        if xs.last() is Sent {
            let ps = xs.last()->Sent_ps;
            assert((sents(a) + sents(xs.drop_last())).push(ps) =~= sents(a) + sents(xs.drop_last()).push(ps));
        }
    }
}

pub proof fn lemma_sents_none(xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Sent),
    ensures
        sents(xs) == Seq::<Seq<SpecOutPacket>>::empty(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(xs.last() == xs[xs.len() - 1]);
        assert forall|i: int| 0 <= i < xs.drop_last().len() implies !(#[trigger] xs.drop_last()[i] is Sent) by {
            assert(xs[i] == xs.drop_last()[i]);
        }
        lemma_sents_none(xs.drop_last());
    }
}

/// What was taken stays so when the lives grow.
proof fn lemma_taken_grows(a: Seq<Life>, b: Seq<Life>, at: int)
    requires
        grows(a, b),
        taken(a, at),
    ensures
        taken(b, at),
{
    let (j, i) = choose|j: int, i: int| #![trigger a[j].acts[i]] 0 <= j < a.len() && 0 <= i < a[j].acts.len() && takes(a[j].acts[i], at);
    assert(life_grows(a[j], b[j]));
    assert(b[j].acts[i] == a[j].acts[i]) by {
        assert(a[j].acts[i] == b[j].acts.take(a[j].acts.len() as int)[i]);
    }
}

/// `all_sent` over a longer history whose new datagrams are accounted for.
pub proof fn lemma_all_sent_more(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, a: Seq<Life>, b: Seq<Life>)
    requires
        all_sent(h, cfg, a),
        h.is_prefix_of(h2),
        grows(a, b),
        forall|at: int| h.len() <= at < h2.len() && #[trigger] h2[at] is Sent ==> taken(b, at) || stateless_at(h2, cfg, at),
    ensures
        all_sent(h2, cfg, b),
{
    reveal(close_bytes);
    assert forall|at: int| 0 <= at < h2.len() && #[trigger] h2[at] is Sent implies taken(b, at) || stateless_at(h2, cfg, at) by {
        if at < h.len() {
            assert(h[at] == h2[at]);
            if taken(a, at) {
                lemma_taken_grows(a, b, at);
            } else {
                assert(stateless_at(h, cfg, at));
                assert(h[at - 1] == h2[at - 1]);
                assert(h.take(at - 1) =~= h2.take(at - 1));
            }
        }
    }
}

/// `sends_told` after a unit that sent nothing and left every connection's log as it was.
proof fn lemma_told_quiet(old: SpecServer, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock),
        forall|at: int| old.hist.len() <= at < new.hist.len() && #[trigger] new.hist[at] is Sent ==> stateless_at(new.hist, new.cfg, at),
        new.cfg == old.cfg,
        new.slots.dom() == old.slots.dom(),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> new.slots[c].q.h3s.conn.v_out_log() == old.slots[c].q.h3s.conn.v_out_log() && slot_same(
            old.slots[c],
            new.slots[c],
        ),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == w,
{
    lemma_quiet(old, new, w);
    lemma_grows_refl(w.ls);
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w.ls);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies sents(w.ls[w.who[c]].acts) == sent_log(new.slots[c].q) by {
        assert(old.slots.dom().contains(c));
        assert(old.slots.contains_key(c));
    }
    lemma_heard_quiet(old, new, w);
    w
}

/// `heard_ok` when no life did anything.
proof fn lemma_heard_quiet(old: SpecServer, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        heard_ok(old, w),
        old.hist.is_prefix_of(new.hist),
        new.cfg == old.cfg,
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> slot_same(old.slots[c], new.slots[c]),
    ensures
        heard_ok(new, w),
{
    assert forall|j: int| 0 <= j < w.ls.len() implies acts_idle((#[trigger] w.ls[j]).acts, w.ls[j].acts) by {
        assert(w.ls[j].acts =~= w.ls[j].acts.take(w.ls[j].acts.len() as int));
    }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies slot_same(old.slots[c], new.slots[c]) by {
        assert(old.slots.dom().contains(c));
        assert(old.slots.contains_key(c));
    }
    lemma_heard_but(old, new, w, w, -1);
}

/// A slot's step by which its connection sent nothing.
proof fn lemma_told_slot(old: SpecServer, new: SpecServer, w: World, c: ConnId) -> (w2: World)
    requires
        sends_told(old, w),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock) && !(new.hist[at] is Sent),
        sent_none(old.slots[c].q, new.slots[c].q),
        slot_same(old.slots[c], new.slots[c]),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == w,
{
    assert(new.slots.dom() =~= old.slots.dom());
    lemma_told_quiet(old, new, w)
}

/// A clock read.
#[verifier::spinoff_prover]
proof fn lemma_told_clock(old: SpecServer, e: Ev, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        observe_ok(old, e, new),
        e is Clock,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == tick_next(old, w),
{
    let w2 = lemma_tick(old, e, new, w);
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w2.ls);
    let xs = seq![Act::Tick { at: old.hist.len() as int }];
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies sents(w2.ls[w2.who[c]].acts) == sent_log(new.slots[c].q) by {
        assert(w.who.contains_key(c));
        let l = w.ls[w.who[c]];
        assert(w2.ls[w.who[c]] == more(l, xs));
        lemma_sents_more(l.acts, xs);
        lemma_sents_none(xs);
        assert(sents(l.acts) + Seq::<Seq<SpecOutPacket>>::empty() =~= sents(l.acts));
    }
    assert forall|j: int| 0 <= j < w.ls.len() implies sents(w2.ls[j].acts) == sents((#[trigger] w.ls[j]).acts) by {
        lemma_sents_more(w.ls[j].acts, xs);
        lemma_sents_none(xs);
        assert(sents(w.ls[j].acts) + Seq::<Seq<SpecOutPacket>>::empty() =~= sents(w.ls[j].acts));
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies (#[trigger] w2.ls[j]).out == w.ls[j].out && sents(w2.ls[j].acts) == sents(
        w.ls[j].acts,
    ) by {
        assert(sents(w.ls[j].acts) == sents(w2.ls[j].acts));
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies acts_idle(w.ls[j].acts, (#[trigger] w2.ls[j]).acts) by {
        lemma_idle_more(w.ls[j].acts, xs);
        lemma_idle_more(w.ls[j].acts, Seq::empty());
        assert(w.ls[j].acts + Seq::<Act>::empty() =~= w.ls[j].acts);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_same(old.slots[c], new.slots[c]) by {}
    assert(w2.ls =~= tick_next(old, w).ls);
    lemma_heard_but(old, new, w, w2, -1);
    w2
}

/// Acts that received nothing, after others.
pub proof fn lemma_idle_more(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !is_rx(#[trigger] xs[i]),
    ensures
        acts_idle(a, a + xs),
{
    assert(a =~= (a + xs).take(a.len() as int));
    assert forall|i: int| a.len() <= i < (a + xs).len() implies !is_rx(#[trigger] (a + xs)[i]) by {
        assert((a + xs)[i] == xs[i - a.len()]);
    }
}

/// A slot dropped.
#[verifier::spinoff_prover]
proof fn lemma_told_gone(old: SpecServer, new: SpecServer, w: World, c: ConnId) -> (w2: World)
    requires
        sends_told(old, w),
        old.slots.contains_key(c),
        !new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        new.hist == old.hist,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == gone_next(old, w, c),
{
    assert(new.slots.dom() =~= old.slots.dom().remove(c));
    let w2 = lemma_gone(old, new, w, c);
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w2.ls);
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies sents(w2.ls[w2.who[d]].acts) == sent_log(new.slots[d].q) by {
        assert(w.who.contains_key(d) && w.who.contains_key(c));
        assert(old.slots.dom().contains(d));
        assert(old.slots.contains_key(d));
    }
    assert(sents(w2.ls[w.who[c]].acts) == sents(w.ls[w.who[c]].acts)) by {
        let (l, xs) = (w.ls[w.who[c]], seq![Act::Gone { at: old.hist.len() as int }]);
        assert(w.who.dom().contains(c));
        lemma_sents_more(l.acts, xs);
        lemma_sents_none(xs);
        assert(sents(l.acts) + Seq::<Seq<SpecOutPacket>>::empty() =~= sents(l.acts));
    }
    let xs = seq![Act::Gone { at: old.hist.len() as int }];
    assert forall|j: int| 0 <= j < w2.ls.len() implies acts_idle(w.ls[j].acts, (#[trigger] w2.ls[j]).acts) by {
        lemma_idle_more(w.ls[j].acts, xs);
        lemma_idle_more(w.ls[j].acts, Seq::empty());
        assert(w.ls[j].acts + Seq::<Act>::empty() =~= w.ls[j].acts);
    }
    lemma_heard_but(old, new, w, w2, -1);
    w2
}

/// The acts of a transmit unit: its datagrams `h[n]..`, each with the packets that the connection's log gained, and the generations
/// `gs` of their keys (`sealed::unit_gens`).
pub open spec fn sent_acts(n: int, q0: SpecQuicServer, q1: SpecQuicServer, k: int, gs: Seq<Seq<nat>>) -> Seq<Act> {
    let m = q0.h3s.conn.v_out_log().len() as int;
    Seq::new(k as nat, |i: int| Act::Sent { at: n + i, ps: q1.h3s.conn.v_out_log()[m + i].packets, gens: gs[i] })
}

/// From `w` to `w2` by a transmit unit on slot `c`: its life did `sent_acts`, and nothing else moved.
#[verifier::opaque]
pub open spec fn acts_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, w2: World) -> bool {
    let n = old.hist.len() as int;
    &&& w2.who == w.who && w.who.contains_key(c)
    &&& w2.ls == w.ls.update(w.who[c], more(w.ls[w.who[c]], sent_acts(n, old.slots[c].q, new.slots[c].q, new.hist.len() - n, unit_gens(old, c, now, new))))
}

/// A chain of `k` transmits adds `k` datagrams to the log.
pub proof fn lemma_chain_log(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[i].h3s.conn.v_out_log().len() == chain[0].h3s.conn.v_out_log().len() + i,
        chain[0].h3s.conn.v_out_log().is_prefix_of(chain[i].h3s.conn.v_out_log()),
        rx_same(chain[0], chain[i]),
    decreases i,
{
    if i > 0 {
        lemma_chain_log(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        lemma_sent_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
        lemma_transmit_rx(chain[i - 1], now, chain[i], Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
        let (a, b, c) = (chain[0].h3s.conn.v_out_log(), chain[i - 1].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(a =~= c.take(a.len() as int)) by {
            assert forall|j: int| 0 <= j < a.len() implies a[j] == c[j] by {
                assert(a[j] == b.take(a.len() as int)[j]);
            }
        }
    }
}

proof fn lemma_sents_sent(n: int, q0: SpecQuicServer, q1: SpecQuicServer, k: int, gs: Seq<Seq<nat>>, i: int)
    requires
        0 <= i <= k,
    ensures
        sents(sent_acts(n, q0, q1, k, gs).take(i)) == Seq::new(i as nat, |j: int| q1.h3s.conn.v_out_log()[q0.h3s.conn.v_out_log().len() + j].packets),
    decreases i,
{
    let xs = sent_acts(n, q0, q1, k, gs);
    let f = |j: int| q1.h3s.conn.v_out_log()[q0.h3s.conn.v_out_log().len() + j].packets;
    if i == 0 {
        assert(Seq::new(0nat, f) =~= Seq::<Seq<SpecOutPacket>>::empty());
    } else {
        lemma_sents_sent(n, q0, q1, k, gs, i - 1);
        assert(xs.take(i).drop_last() =~= xs.take(i - 1));
        assert(xs.take(i).last() == xs[i - 1]);
        assert(Seq::new((i - 1) as nat, f).push(f(i - 1)) =~= Seq::new(i as nat, f));
    }
}

/// A life that sent what `q0` had logged has, with the acts of a transmit unit, sent what `q1` has.
proof fn lemma_sents_on(acts: Seq<Act>, n: int, q0: SpecQuicServer, q1: SpecQuicServer, k: int, gs: Seq<Seq<nat>>)
    requires
        0 <= k,
        sents(acts) == sent_log(q0),
        q0.h3s.conn.v_out_log().is_prefix_of(q1.h3s.conn.v_out_log()),
        q1.h3s.conn.v_out_log().len() == q0.h3s.conn.v_out_log().len() + k,
    ensures
        sents(acts + sent_acts(n, q0, q1, k, gs)) == sent_log(q1),
{
    let xs = sent_acts(n, q0, q1, k, gs);
    lemma_sents_more(acts, xs);
    lemma_sents_sent(n, q0, q1, k, gs, k);
    assert(xs.take(k) =~= xs);
    let (a, b) = (q0.h3s.conn.v_out_log(), q1.h3s.conn.v_out_log());
    assert(sents(acts) + sents(xs) =~= sent_log(q1)) by {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(a[i] == b.take(a.len() as int)[i]);
        }
    }
}

/// Each act of a transmit unit is a datagram that the connection logged in it.
proof fn lemma_sent_new(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, w2: World)
    requires
        acts_sent(old, c, now, new, w, w2),
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.hist.len() <= new.hist.len(),
        sent_log(new.slots[c].q).len() == sent_log(old.slots[c].q).len() + new.hist.len() - old.hist.len(),
    ensures
        sends_new(old, new, w, w2),
{
    reveal(acts_sent);
    let (n, q0, q1, j) = (old.hist.len() as int, old.slots[c].q, new.slots[c].q, w.who[c]);
    let xs = sent_acts(n, q0, q1, new.hist.len() - n, unit_gens(old, c, now, new));
    let l = w.ls[j];
    assert(w2.ls[j] == more(l, xs));
    assert forall|e: int, i: int| #![trigger w2.ls[e].acts[i]] 0 <= e < w2.ls.len() && (if e < w.ls.len() { w.ls[e].acts.len() } else { 0 })
        <= i < w2.ls[e].acts.len() implies (w2.ls[e].acts[i] matches Act::Sent { at, ps, .. } ==> n <= at && exists|c: ConnId, m: int|
        #[trigger] logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c) && w2.who[c] == e) by {
        assert(e == j) by {
            if e != j {
                assert(w2.ls[e] == w.ls[e]);
            }
        }
        let x = i - l.acts.len();
        assert(w2.ls[j].acts[i] == xs[x]);
        assert(xs[x] matches Act::Sent { at, .. } && at == n + x);
        assert(logged_since(old, new, c, q0.h3s.conn.v_out_log().len() + x, n + x, xs[x]->Sent_ps));
        assert(w2.who.contains_key(c) && w2.who[c] == e);
    }
}

/// What a transmit unit's chain of sends comes to: a datagram in the log for each event, and nothing received.
pub proof fn lemma_chain_ends(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        ({
            let (a, b) = (old.slots[c].q.h3s.conn.v_out_log(), new.slots[c].q.h3s.conn.v_out_log());
            a.is_prefix_of(b) && b.len() == a.len() + new.hist.len() - old.hist.len()
        }),
        slot_same(old.slots[c], new.slots[c]),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let n = old.hist.len() as int;
    let k = new.hist.len() - n;
    lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, k);
    if chain[k + 1] != chain[k] {
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_transmit_rx(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    assert forall|at: int| n <= at < new.hist.len() implies !(#[trigger] new.hist[at] is Clock) by {
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, at - n));
    }
}

/// A transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_told_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        sent_ok(old, c, now, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        acts_sent(old, c, now, new, w, w2),
        w2 == sent_next(old, new, w, c, now),
{
    reveal(acts_sent);
    lemma_chain_ends(old, c, now, new);
    let (n, m) = (old.hist.len() as int, new.hist.len() as int);
    let k = m - n;
    let (q0, q1) = (old.slots[c].q, new.slots[c].q);
    let gs = unit_gens(old, c, now, new);
    let xs = sent_acts(n, q0, q1, k, gs);
    let j = w.who[c];
    assert(w.who.dom().contains(c));
    assert(w.who.contains_key(c));
    assert(new.slots.dom() =~= old.slots.dom());
    assert(old.hist.is_prefix_of(new.hist));
    let ow = owned(w.owner, n, m, j);
    assert forall|i: int, at: int| 0 <= i < xs.len() && #[trigger] takes(xs[i], at) implies 0 <= at < m && ow.contains_key(at) && ow[at] == j by {
        assert(at == n + i);
        assert(vstd::set_lib::set_int_range(n, m).contains(at));
        assert(!w.owner.contains_key(at));
    }
    let w2 = lemma_touch(old, new, w, c, xs);
    let l = w.ls[j];
    assert(w2.ls[j] == more(l, xs));
    assert forall|at: int| n <= at < m && #[trigger] new.hist[at] is Sent implies taken(w2.ls, at) || stateless_at(new.hist, new.cfg, at) by {
        let i = l.acts.len() + (at - n);
        assert(w2.ls[j].acts[i] == xs[at - n]);
        assert(takes(w2.ls[j].acts[i], at));
    }
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w2.ls);
    lemma_sents_on(l.acts, n, q0, q1, k, gs);
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies sents(w2.ls[w2.who[d]].acts) == sent_log(new.slots[d].q) by {
        if d != c {
            assert(w.who.contains_key(d) && w.who.contains_key(c));
            assert(old.slots.dom().contains(d));
            assert(old.slots.contains_key(d));
        }
    }
    assert(led(w2, j)) by {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
    }
    lemma_sent_new(old, c, now, new, w, w2);
    lemma_heard_sent(old, new, w, w2, c, xs);
    w2
}

/// `heard_ok` when one life did `xs`, which received nothing.
proof fn lemma_heard_sent(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, xs: Seq<Act>)
    requires
        world_ok(old, w),
        heard_ok(old, w),
        w.who.contains_key(c),
        old.hist.is_prefix_of(new.hist),
        new.cfg == old.cfg,
        forall|i: int| 0 <= i < xs.len() ==> !is_rx(#[trigger] xs[i]),
        forall|d: ConnId| #[trigger] old.slots.contains_key(d) ==> slot_same(old.slots[d], new.slots[d]),
        w2.who == w.who,
        w.owner.submap_of(w2.owner),
        w2.ls == w.ls.update(w.who[c], more(w.ls[w.who[c]], xs)),
    ensures
        heard_ok(new, w2),
{
    assert forall|j: int| 0 <= j < w2.ls.len() implies acts_idle(w.ls[j].acts, (#[trigger] w2.ls[j]).acts) by {
        lemma_idle_more(w.ls[j].acts, xs);
        lemma_idle_more(w.ls[j].acts, Seq::empty());
        assert(w.ls[j].acts + Seq::<Act>::empty() =~= w.ls[j].acts);
    }
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies slot_same(old.slots[d], new.slots[d]) by {
        assert(old.slots.dom().contains(d));
        assert(old.slots.contains_key(d));
    }
    lemma_heard_but(old, new, w, w2, -1);
}

/// The datagram a connection is accepted for goes to an ID of 8 bytes or more (RFC 9000 §7.2).
proof fn lemma_od_long(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        quictls::cids::initial_od(d) matches Some(od) && od.len() >= 8,
{
    let x = lemma_first_packet(d, path, now, r, tp, q, ev);
    reveal(first_packet);
}

/// The life of the connection `accept` made, and that it received what the connection did, from its log.
#[verifier::spinoff_prover]
proof fn lemma_accepted_life(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, r: int) -> (x: (ConnId, Life))
    requires
        accepted(old, d, from, now, rnd, new),
        drew_tls(old.hist, r, rnd.tls),
        turn_at(old.hist, r),
    ensures
        new.slots.contains_key(x.0) && !old.slots.contains_key(x.0) && units_frame(old, new, Some(x.0)),
        sent_log(new.slots[x.0].q) == Seq::<Seq<SpecOutPacket>>::empty(),
        life_begun(new.hist, new.cfg, old.hist.len() as int, x.1, new.slots[x.0].q),
        forall|i: int| 0 <= i < x.1.acts.len() ==> ((#[trigger] x.1.acts[i]) matches Act::Tls { rand, .. } ==> rand == r),
        x.0 == new_slot(old, new),
        x.1 == life_of(new.slots[x.0].q, d, old.hist.len() as int, r),
{
    let kr = rand_keyed(rnd, old.cfg.reset_key);
    let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, kr, tp, Some(new.slots[c].q), ev)
            && new.slots[c].q.tls.cfg == old.cfg.chains && units_frame(old, new, Some(c)) && quic::api_spec::p10a::tp_for(tp, old.cfg.params, token_od(old, d, from, now));
    assert(new_slot(old, new) == c) by {
        let e = new_slot(old, new);
        assert(new.slots.contains_key(e) && !old.slots.contains_key(e));
    }
    let q = new.slots[c].q;
    lemma_sent_accept(d, 0, now, kr, tp, q, ev);
    assert(sent_log(q) =~= Seq::<Seq<SpecOutPacket>>::empty());
    lemma_accept_rx(d, 0, now, kr, tp, q, ev);
    let n = old.hist.len() as int;
    assert(new.hist[n] == (Ev::Recv { now, from, bytes: d }));
    assert(new.hist[r] == old.hist[r]);
    lemma_od_long(d, 0, now, kr, tp, q, ev);
    let l = lemma_told_first(new.hist, new.cfg.chains, q.tls.tp, q.log, rnd.tls, n, r);
    crate::tp_ids::lemma_ids_born(old, new.hist, d, from, now, kr, tp, q, ev, n, l.odcid);
    assert(is_rx(l.acts[0]));
    (c, l)
}

/// `l` is a life that the datagram `h[n]` began, of the connection `q`.
spec fn life_begun(h: Seq<Ev>, cfg: SpecConfig, n: int, l: Life, q: SpecQuicServer) -> bool {
    &&& l.acts.len() > 0
    &&& rx_acts(l.acts, n)
    &&& l.out == Map::<u64, Seq<u8>>::empty()
    &&& l.chals == IMap::<(int, int), Addr>::empty()
    &&& l.ids == IMap::<u64, (int, int)>::empty()
    &&& l.acts[0] is Opened || l.acts[0] is Refused
    &&& slot_told(h, cfg, l, q)
    &&& begins(h, l, l.acts[0])
    &&& first_ids(h, cfg, l, l.acts[0])
    &&& q.stash is None
}

/// A slot made: its life begins with the datagram's packets.
#[verifier::spinoff_prover]
proof fn lemma_told_born(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World, r: int) -> (w2: World)
    requires
        sends_told(old, w),
        accepted(old, d, from, now, rnd, new),
        drew_tls(old.hist, r, rnd.tls),
        turn_at(old.hist, r),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == born_next(old, w, new_slot(old, new), life_of(new.slots[new_slot(old, new)].q, d, old.hist.len() as int, r)),
        new.slots != old.slots,
{
    let (c, l) = lemma_accepted_life(old, d, from, now, rnd, new, r);
    assert(new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }));
    lemma_turn_tick(old.hist, new.hist, r);
    lemma_came_first(new.hist, new.cfg, l, old.hist.len() as int, r);
    lemma_told_made(old, new, w, c, l)
}

#[verifier::spinoff_prover]
proof fn lemma_told_made(old: SpecServer, new: SpecServer, w: World, c: ConnId, l: Life) -> (w2: World)
    requires
        sends_told(old, w),
        !old.slots.contains_key(c) && new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        new.hist.len() == old.hist.len() + 1,
        old.hist.is_prefix_of(new.hist),
        new.hist.last() is Recv,
        life_begun(new.hist, new.cfg, old.hist.len() as int, l, new.slots[c].q),
        all_came(new.hist, new.cfg, l),
        sent_log(new.slots[c].q) == Seq::<Seq<SpecOutPacket>>::empty(),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == born_next(old, w, c, l),
{
    assert(new.slots.dom() =~= old.slots.dom().insert(c));
    let w2 = lemma_born(old, new, w, c, l);
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w2.ls);
    assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) implies sents(w2.ls[w2.who[e]].acts) == sent_log(new.slots[e].q) by {
        if e != c {
            assert(w.who.contains_key(e));
            assert(old.slots.dom().contains(e));
            assert(old.slots.contains_key(e));
        } else {
            lemma_sents_none(l.acts);
        }
    }
    lemma_heard_made(old, new, w, w2, c, l);
    w2
}

/// `heard_ok` with the life begun.
#[verifier::spinoff_prover]
proof fn lemma_heard_made(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, l: Life)
    requires
        world_ok(old, w),
        heard_ok(old, w),
        !old.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        life_begun(new.hist, new.cfg, old.hist.len() as int, l, new.slots[c].q),
        all_came(new.hist, new.cfg, l),
        w2.who == w.who.insert(c, w.ls.len() as int),
        w.owner.submap_of(w2.owner),
        w2.ls == w.ls.push(l),
    ensures
        heard_ok(new, w2),
{
    let k = w.ls.len() as int;
    assert forall|j: int| 0 <= j < w2.ls.len() && j != k implies j < k && w2.ls[j] == w.ls[j] && acts_idle(w.ls[j].acts, (#[trigger] w2.ls[j]).acts) by {
        assert(w.ls[j].acts =~= w.ls[j].acts.take(w.ls[j].acts.len() as int));
    }
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) && w2.who[d] != k implies w.who.contains_key(d) && slot_same(
        old.slots[d],
        new.slots[d],
    ) by {
        assert(d != c);
        assert(w.who.contains_key(d));
        assert(old.slots.dom().contains(d));
        assert(old.slots.contains_key(d));
    }
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) && w2.who[d] == k implies d == c by {
        if d != c {
            assert(w.who.contains_key(d));
        }
    }
    lemma_heard_but(old, new, w, w2, k);
}

/// Slot `s` keeps the datagram `d`, received as `e`.
spec fn kept_as(s: SpecSlot, d: Option<Seq<u8>>, e: Ev) -> bool {
    s.q.stash matches Some((x, p)) && d == Some(x) && s.addrs.contains_key(p) && e is Recv && e->Recv_from == s.addrs[p]
}

/// A step of slot `c` that took the packets of `d` (`h[at]`), or called TLS with the draw `h[r]`, and sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_told_rx(old: SpecServer, new: SpecServer, w: World, c: ConnId, d: Option<Seq<u8>>, rt: Seq<u8>, at: int, r: int) -> (w2: World)
    requires
        sends_told(old, w),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        forall|i: int| old.hist.len() <= i < new.hist.len() ==> !(#[trigger] new.hist[i] is Clock) && !(new.hist[i] is Sent),
        sent_none(old.slots[c].q, new.slots[c].q),
        rx_stepped(old.slots[c].q, new.slots[c].q, d, rt),
        drew_tls(old.hist, r, rt),
        turn_at(old.hist, r),
        d matches Some(x) ==> held_at(new.hist, owned(w.owner, old.hist.len() as int, new.hist.len() as int, w.who[c]), w.who[c], x, at),
        at >= old.hist.len() || late(old.slots[c].q.tls.cfg, old.slots[c].q.tls.tp, old.slots[c].q.log, new.slots[c].q.log),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
        new.slots[c].q.stash == old.slots[c].q.stash || new.slots[c].q.stash is None || kept_as(new.slots[c], d, new.hist[at]),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == heard_next(old, new, w, c, at, r),
{
    let (n, m, j) = (old.hist.len() as int, new.hist.len() as int, w.who[c]);
    let l = w.ls[j];
    assert(new.slots.dom() =~= old.slots.dom());
    assert(w.who.dom().contains(c));
    assert(w.who.contains_key(c));
    assert(new.hist[r] == old.hist[r]);
    let xs = lemma_heard_acts(old, new, w, c, d, rt, at, r);
    lemma_came_step(old, new, w, c, xs, at, r);
    let w2 = lemma_touch(old, new, w, c, xs);
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w2.ls);
    lemma_sents_more(l.acts, xs);
    lemma_sents_none(xs);
    assert(sents(l.acts) + Seq::<Seq<SpecOutPacket>>::empty() =~= sents(l.acts));
    assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) implies sents(w2.ls[w2.who[e]].acts) == sent_log(new.slots[e].q) by {
        assert(w.who.contains_key(e));
        assert(old.slots.dom().contains(e));
        assert(old.slots.contains_key(e));
    }
    assert(led(w2, j)) by {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
    }
    assert forall|e: int, i: int| #![trigger w2.ls[e].acts[i]] 0 <= e < w2.ls.len() && (if e < w.ls.len() { w.ls[e].acts.len() } else { 0 })
        <= i < w2.ls[e].acts.len() implies !(w2.ls[e].acts[i] is Sent) by {
        assert(e == j);
        assert(w2.ls[j].acts[i] == xs[i - l.acts.len()]);
    }
    lemma_heard_rx(old, new, w, w2, c, d, at, xs);
    w2
}

/// The step's acts came in the turn, or were held back.
proof fn lemma_came_step(old: SpecServer, new: SpecServer, w: World, c: ConnId, xs: Seq<Act>, at: int, r: int)
    requires
        world_ok(old, w),
        heard_ok(old, w),
        w.who.contains_key(c),
        old.hist.is_prefix_of(new.hist),
        new.cfg == old.cfg,
        turn_at(old.hist, r),
        forall|i: int| old.hist.len() <= i < new.hist.len() ==> !(#[trigger] new.hist[i] is Clock),
        rx_acts(xs, at),
        step_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, r, xs),
        forall|i: int| 0 <= i < xs.len() ==> ((#[trigger] xs[i]) is Tls || 0 <= at < new.hist.len() && new.hist[at] is Recv),
        forall|i: int| 0 <= i < xs.len() ==> taken_now(old.hist, old.cfg, w.ls[w.who[c]], at, #[trigger] xs[i]),
    ensures
        all_came(new.hist, new.cfg, more(w.ls[w.who[c]], xs)),
{
    let l = w.ls[w.who[c]];
    assert(all_came(old.hist, old.cfg, l)) by {
        reveal(heard_ok);
        assert(life_told(old.hist, old.cfg, l));
    }
    lemma_came_more(old.hist, new.hist, old.cfg, l, xs, at, r);
}

#[verifier::spinoff_prover]
proof fn lemma_heard_rx(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, d: Option<Seq<u8>>, at: int, xs: Seq<Act>)
    requires
        world_ok(old, w),
        heard_ok(old, w),
        w.who.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        w2.who == w.who,
        w2.owner == owned(w.owner, old.hist.len() as int, new.hist.len() as int, w.who[c]),
        w2.ls == w.ls.update(w.who[c], more(w.ls[w.who[c]], xs)),
        slot_told(new.hist, new.cfg, more(w.ls[w.who[c]], xs), new.slots[c].q),
        all_came(new.hist, new.cfg, more(w.ls[w.who[c]], xs)),
        d matches Some(x) ==> held_at(new.hist, w2.owner, w.who[c], x, at),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
        new.slots[c].q.stash == old.slots[c].q.stash || new.slots[c].q.stash is None || kept_as(new.slots[c], d, new.hist[at]),
    ensures
        heard_ok(new, w2),
{
    let k = w.who[c];
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    assert forall|i: int| w.owner.contains_key(i) implies w2.owner.contains_key(i) && w2.owner[i] == #[trigger] w.owner[i] by {}
    assert(w.owner.submap_of(w2.owner));
    assert(stash_told(new.hist, w2.owner, k, new.slots[c])) by {
        if b.stash == a.stash {
            assert(stash_told(old.hist, w.owner, k, old.slots[c])) by { reveal(heard_ok) }
            lemma_stash_kept(old.hist, new.hist, w.owner, w2.owner, k, old.slots[c], new.slots[c]);
        } else if b.stash is Some {
            assert(kept_at(new.hist, w2.owner, k, new.slots[c], at));
        }
    }
    assert forall|j: int| 0 <= j < w2.ls.len() && j != k implies acts_idle(w.ls[j].acts, (#[trigger] w2.ls[j]).acts) by {
        assert(w.ls[j].acts =~= w.ls[j].acts.take(w.ls[j].acts.len() as int));
    }
    assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && w2.who[e] != k implies slot_same(old.slots[e], new.slots[e]) by {
        assert(w.who.contains_key(e));
        assert(old.slots.dom().contains(e));
        assert(old.slots.contains_key(e));
    }
    lemma_heard_but(old, new, w, w2, k);
}

/// A datagram to a connection there is.
#[verifier::spinoff_prover]
proof fn lemma_told_delivered(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World, r: int)
    -> (w2: World)
    requires
        sends_told(old, w),
        drew_tls(old.hist, r, rnd.tls),
        turn_at(old.hist, r),
        delivered(old, c, d, from, now, rnd, new),
        new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == heard_next(old, new, w, c, old.hist.len() as int, r),
{
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_sent_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    let n = old.hist.len() as int;
    assert(vstd::set_lib::set_int_range(n, n + 1).contains(n));
    assert(!w.owner.contains_key(n));
    lemma_told_rx(old, new, w, c, Some(d), rnd.tls, n, r)
}

/// A client's Initial for no connection there is.
#[verifier::spinoff_prover]
proof fn lemma_told_initial(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World, r: int) -> (w2: World)
    requires
        sends_told(old, w),
        initial_ok(old, d, from, now, rnd, new),
        shell_route(old, d, from) is NewInitial,
        drew_tls(old.hist, r, rnd.tls),
        turn_at(old.hist, r),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == if new.slots == old.slots { w } else { born_next(old, w, new_slot(old, new), life_of(new.slots[new_slot(old, new)].q, d, old.hist.len() as int, r)) },
{
    hide(initial_ok);
    hide(accepted);
    hide(retry_sent);
    hide(route_spec);
    hide(sends_told);
    hide(sends_new);
    hide(life_of);
    hide(born_next);
    hide(new_slot);
    crate::theorem::lemma_initial_cases(old, d, from, now, rnd, new);
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    if new.hist == recv && new.slots == old.slots && units_frame(old, new, None) {
        lemma_told_unanswered(old, d, from, now, new, w)
    } else if accepted(old, d, from, now, rnd, new) {
        lemma_told_born(old, d, from, now, rnd, new, w, r)
    } else {
        lemma_told_answered(old, d, from, now, rnd, new, w)
    }
}

/// An Initial that nothing answered.
#[verifier::spinoff_prover]
proof fn lemma_told_unanswered(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
        new.slots == old.slots,
        units_frame(old, new, None),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == w,
{
    lemma_told_quiet(old, new, w)
}

/// An Initial answered with no connection made: a close or a Retry.
#[verifier::spinoff_prover]
proof fn lemma_told_answered(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        shell_route(old, d, from) is NewInitial,
        refused_sent(old, d, from, now, new) || retry_sent(old, d, from, now, rnd, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == w,
        new.slots == old.slots,
{
    hide(retry_sent);
    hide(route_spec);
    if refused_sent(old, d, from, now, new) {
        lemma_told_refused(old, d, from, now, new, w)
    } else {
        lemma_told_retry(old, d, from, now, rnd, new, w)
    }
}

/// A refusing close.
#[verifier::spinoff_prover]
proof fn lemma_told_refused(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        shell_route(old, d, from) is NewInitial,
        refused_sent(old, d, from, now, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == w,
        new.slots == old.slots,
{
    lemma_refused_answers(old, d, from, now, new);
    lemma_told_quiet(old, new, w)
}

/// The refusing unit's two events: the datagram, and the close in answer.
#[verifier::spinoff_prover]
proof fn lemma_refused_answers(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer)
    requires
        shell_route(old, d, from) is NewInitial,
        refused_sent(old, d, from, now, new),
    ensures
        old.hist.is_prefix_of(new.hist),
        new.hist.len() == old.hist.len() + 2,
        new.hist[old.hist.len() as int] is Recv,
        new.hist[old.hist.len() as int + 1] is Sent,
        stateless_at(new.hist, new.cfg, old.hist.len() as int + 1),
        new.slots == old.slots && new.cfg == old.cfg,
{
    hide(route_spec);
    reveal(refused_close);
    reveal(close_bytes);
    crate::theorem::lemma_new_initial(old, d, from);
    crate::theorem::lemma_initial_ids(d, old.route);
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    let n = old.hist.len() as int;
    assert(old.hist =~= recv.take(n));
    assert(new.hist.take(n + 1) =~= recv);
    assert(old.hist =~= new.hist.take(n));
    assert(new.hist[n] == new.hist.take(n + 1)[n]);
    assert(close_bytes(new.hist, new.cfg, n + 1));
}

/// A Retry.
#[verifier::spinoff_prover]
proof fn lemma_told_retry(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        retry_sent(old, d, from, now, rnd, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == w,
        new.slots == old.slots,
{
    hide(retry_sent);
    lemma_retry_answers(old, d, from, now, rnd, new);
    lemma_told_quiet(old, new, w)
}

/// The Retry unit's two events: the datagram, and the Retry in answer.
#[verifier::spinoff_prover]
proof fn lemma_retry_answers(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        retry_sent(old, d, from, now, rnd, new),
    ensures
        old.hist.is_prefix_of(new.hist),
        new.hist.len() == old.hist.len() + 2,
        new.hist[old.hist.len() as int] is Recv,
        new.hist[old.hist.len() as int + 1] is Sent,
        stateless_at(new.hist, new.cfg, old.hist.len() as int + 1),
        new.slots == old.slots && new.cfg == old.cfg,
{
    hide(initial_of);
    hide(rfc_retry_packet);
    hide(retry_token);
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    let n = old.hist.len() as int;
    assert(old.hist =~= recv.take(n));
    lemma_told_answer(old, recv, new);
    let h = new.hist;
    assert(h[n + 1] == h.last());
    assert(retry_is(h[n], h[n + 1], new.cfg, retry_scid(rnd))) by {
        reveal(retry_is);
    }
}

/// A datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_told_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World, r: int) -> (w2: World)
    requires
        sends_told(old, w),
        bits_drawn(old.hist, rnd),
        dispatch_ok(old, d, from, now, rnd, new),
        drew_tls(old.hist, r, rnd.tls),
        turn_at(old.hist, r),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        r == draw_ix(old.hist) ==> w2 == dgram_next(old, Unit::Datagram { d, from, now, rnd }, new, w),
{
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    let n = old.hist.len() as int;
    assert(old.hist =~= recv.take(n));
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
            lemma_told_delivered(old, c, d, from, now, rnd, new, w, r)
        },
        SpecRoute::Reset(c) if old.slots.contains_key(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_sent_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_reset_rx(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_told_slot(old, new, w, c)
        },
        SpecRoute::NewInitial => lemma_told_initial(old, d, from, now, rnd, new, w, r),
        SpecRoute::VersionNegotiation(v) => {
            lemma_told_answer(old, recv, new);
            assert(new.hist[n + 1] == new.hist.last());
            lemma_told_quiet(old, new, w)
        },
        SpecRoute::Drop => {
            if let Some(p) = rfc_reset_answer(old.cfg.reset_key, d, rnd.tls) {
                lemma_told_answer(old, recv, new);
                assert(new.hist[n + 1] == new.hist.last());
                assert(new.hist.take(n) =~= old.hist);
                assert(reset_answers(new.hist, new.cfg, n + 1));
            }
            lemma_told_quiet(old, new, w)
        },
        _ => {
            assert(new.hist == recv && new.slots == old.slots);
            lemma_told_quiet(old, new, w)
        },
    }
}

/// A history with a datagram received and one sent in answer.
proof fn lemma_told_answer(old: SpecServer, recv: Seq<Ev>, new: SpecServer)
    requires
        recv.len() == old.hist.len() + 1,
        recv.take(old.hist.len() as int) == old.hist,
        new.hist.len() == recv.len() + 1,
        new.hist.take(recv.len() as int) == recv,
    ensures
        old.hist.is_prefix_of(new.hist),
        new.hist[old.hist.len() as int] == recv.last(),
{
    assert(new.hist[old.hist.len() as int] == new.hist.take(recv.len() as int)[old.hist.len() as int]);
    assert(old.hist =~= new.hist.take(old.hist.len() as int)) by {
        assert forall|i: int| 0 <= i < old.hist.len() implies old.hist[i] == new.hist[i] by {
            assert(new.hist[i] == new.hist.take(recv.len() as int)[i]);
            assert(old.hist[i] == recv.take(old.hist.len() as int)[i]);
        }
    }
}

/// A backlog step: the packets of the datagram it kept, if it kept one.
#[verifier::spinoff_prover]
proof fn lemma_told_pump(old: SpecServer, c: ConnId, now: u64, rnd: SpecRand, new: SpecServer, ev: Seq<AppEvent>, prog: (nat, nat, nat),
    w: World, r: int) -> (w2: World)
    requires
        sends_told(old, w),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog),
        sent_none(old.slots[c].q, new.slots[c].q),
        units_frame(old, new, Some(c)),
        new.slots[c].addrs == old.slots[c].addrs,
        new.hist == old.hist,
        drew_tls(old.hist, r, rnd.tls),
        turn_at(old.hist, r),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == heard_next(old, new, w, c, stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), r),
{
    let q = old.slots[c].q;
    lemma_pump_rx(q, now, rnd, new.slots[c].q, ev, prog);
    let (j, d) = (w.who[c], stashed(q));
    assert(w.who.dom().contains(c));
    assert(w.who.contains_key(c));
    assert(stash_told(old.hist, w.owner, j, old.slots[c])) by { reveal(heard_ok) }
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    lemma_stash_ix(old.hist, w.owner, j, old.slots[c]);
    assert(old.hist =~= old.hist.take(old.hist.len() as int));
    let ow = owned(w.owner, old.hist.len() as int, new.hist.len() as int, j);
    if let Some(x) = d {
        assert(held_at(new.hist, ow, j, x, at)) by {
            assert(w.owner.dom().contains(at));
        }
    }
    lemma_told_rx(old, new, w, c, d, rnd.tls, at, r)
}

/// A datagram unit, with where it drew.
#[verifier::spinoff_prover]
proof fn lemma_told_dgram(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_step(old, u, new),
        unit_turn(old, u),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Datagram,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == moved_next(old, u, new, w),
{
    reveal(moved_next);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let at = choose|at: (int, int)| #[trigger] drew_at(old.hist, u, at);
    lemma_drew_tls(old.hist, u, at, rnd);
    lemma_reset_drawn(old.hist, at.0, rnd);
    lemma_turn_at(old.hist, u, at);
    lemma_draw_ix(old.hist, at.0);
    lemma_told_datagram(old, d, from, now, rnd, new, w, at.0)
}

/// A due timer.
#[verifier::spinoff_prover]
proof fn lemma_told_timer(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_step(old, u, new),
        unit_turn(old, u),
        u is Timer,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == moved_next(old, u, new, w),
{
    reveal(moved_next);
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
        old.timers.contains_key(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
            old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(old, new, Some(c)) && new.hist == old.hist;
    lemma_sent_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
    lemma_timeout_rx(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
    assert(old.hist =~= old.hist.take(old.hist.len() as int));
    lemma_told_slot(old, new, w, c)
}

/// A backlog step, with where it drew.
#[verifier::spinoff_prover]
proof fn lemma_told_pumped(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_step(old, u, new),
        unit_turn(old, u),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Pump,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == moved_next(old, u, new, w),
{
    reveal(moved_next);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist
            && new.slots[c].addrs == old.slots[c].addrs;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
    let (c, ev, prog) = pumped(old, u, new);
    lemma_sent_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
    let at = choose|at: (int, int)| #[trigger] drew_at(old.hist, u, at);
    lemma_drew_tls(old.hist, u, at, rnd);
    lemma_turn_at(old.hist, u, at);
    lemma_draw_ix(old.hist, at.0);
    assert(new.slots[c].addrs == old.slots[c].addrs) by {
        if !new.slots.contains_key(c0) || c != c0 {
            assert(new.slots[c] == old.slots[c]);
        }
    }
    lemma_told_pump(old, c, now, rnd, new, ev, prog, w, at.0)
}

/// The shell's own call on a slot, or a part of its stop.
#[verifier::spinoff_prover]
proof fn lemma_told_called(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_ok(old, u, new),
        u is Slot || u is Part,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        w2 == moved_next(old, u, new, w),
{
    reveal(moved_next);
    match u {
        Unit::Slot { c } => if new.slots.contains_key(c) {
            lemma_call_sent(old.slots[c].q, new.slots[c].q);
            lemma_call_rx(old.slots[c].q, new.slots[c].q);
            lemma_told_slot(old, new, w, c)
        } else {
            lemma_told_gone(old, new, w, c)
        },
        Unit::Part { c, end, now } => {
            let (a, b) = (old.slots[c].q, new.slots[c].q);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
            lemma_sent_shell(a, b, Seq::empty(), 0, arbitrary(), true, ev, Ok(()), now);
            lemma_told_slot(old, new, w, c)
        },
        _ => w,
    }
}

/// One unit, before what HTTP/3 read and answered (`h3_told.rs`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_moved(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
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
        w2 == moved_next(old, u, new, w),
{
    reveal(moved_next);
    match u {
        Unit::Datagram { .. } => lemma_told_dgram(old, u, new, w),
        Unit::Timer { .. } => lemma_told_timer(old, u, new, w),
        Unit::Pump { .. } => lemma_told_pumped(old, u, new, w),
        Unit::Transmit { slot, now } => lemma_told_sent(old, slot, now, new, w),
        Unit::Observe { e } => if e is Clock {
            lemma_told_clock(old, e, new, w)
        } else {
            lemma_told_quiet(old, new, w)
        },
        Unit::Slot { .. } | Unit::Part { .. } => lemma_told_called(old, u, new, w),
        Unit::Told { c, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_sent_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_reset_rx(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_told_slot(old, new, w, c)
        },
        _ => lemma_told_quiet(old, new, w),
    }
}

/// The shell's own call sends nothing.
proof fn lemma_call_sent(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        sent_none(a, b),
{
    let resp = arbitrary::<SpecResponse>();
    let ok = Ok::<(), SendError>(());
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_sent_shell(a, b, out, 0, resp, true, Seq::empty(), ok, 0);
    } else if qs_retire_step(a, b) {
        lemma_sent_shell(a, b, Seq::empty(), 0, resp, true, Seq::empty(), ok, 0);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_sent_shell(a, b, Seq::empty(), id, resp, fin, ev, r, 0);
    }
}

pub proof fn lemma_told_boot(s: SpecServer)
    requires
        first_view(s),
        s.hist.len() == 1 && s.hist[0] is Start,
    ensures
        sends_told(s, World { ls: Seq::empty(), who: Map::empty(), owner: Map::empty() }),
{
    lemma_world_boot(s);
    reveal(heard_ok);
}

/// Every clock read of a life is an act of it, until it is over (`life_ok`).
pub open spec fn ticks_told(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int, at: int| 0 <= j < ls.len() && born(#[trigger] ls[j]) < at < h.len() && #[trigger] h[at] is Clock ==> until_tick(ls[j], at)
        is Some || (before_gone(ls[j]) matches Some(b) && b < at)
}

/// What life `l` sent of its random draws, and the reset tokens with them, is as `fresh_ok` has it.
pub open spec fn all_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int|
        0 <= i < l.acts.len() ==> (#[trigger] l.acts[i] matches Act::Sent { at, ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> fresh_ok(h, cfg, l, at, #[trigger] ps[k]))
}

/// Packet `p` gives each new connection ID the token the server's static key gives it (`fresh_ok`'s).
pub open spec fn keyed(cfg: SpecConfig, p: SpecOutPacket) -> bool {
    forall|i: int|
        0 <= i < p.frames.len() ==> (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { cid, reset_token, .. } ==> reset_token
            == quic::stateless::rfc_reset_token(cfg.reset_key, cid))
}

/// So of every datagram life `l` sent.
pub open spec fn keyed_in(cfg: SpecConfig, l: Life) -> bool {
    forall|i: int|
        0 <= i < l.acts.len() ==> (#[trigger] l.acts[i] matches Act::Sent { ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> keyed(cfg, #[trigger] ps[k]))
}

/// The lives' packets are the run's (`acts_logged`), and every token in those is the key's (`theorem::tokens_sent`).
#[verifier::spinoff_prover]
proof fn lemma_keyed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        acts_logged(run, ls),
        0 <= j < ls.len(),
    ensures
        keyed_in(cfg, ls[j]),
{
    reveal(acts_logged);
    assert forall|i: int| 0 <= i < ls[j].acts.len() implies (#[trigger] ls[j].acts[i] matches Act::Sent { ps, .. } ==> forall|k: int|
        0 <= k < ps.len() ==> keyed(cfg, #[trigger] ps[k])) by {
        if let Act::Sent { at, ps, .. } = ls[j].acts[i] {
            assert(logged_in(run, at, ps));
            let (n, c, m) = choose|n: int, c: ConnId, m: int| 0 <= n < run.len() - 1 && #[trigger] logged_since(run[n], run[n + 1], c, m, at, ps);
            crate::compose::lemma_slot_tokens(h, cfg, run, units, n + 1, c);
            assert forall|k: int| 0 <= k < ps.len() implies keyed(cfg, #[trigger] ps[k]) by {
                lemma_keyed_packet(run[n + 1].slots[c].q, cfg, m, k);
            }
        }
    }
}

proof fn lemma_keyed_packet(q: SpecQuicServer, cfg: SpecConfig, m: int, k: int)
    requires
        tokens_sent(q, cfg.reset_key),
        0 <= m < sent_log(q).len() && 0 <= k < sent_log(q)[m].len(),
    ensures
        keyed(cfg, sent_log(q)[m][k]),
{
    reveal(tokens_sent);
    let log = q.v_conn_spec().out_log;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
    assert(sent_log(q)[m][k] == log[m].packets[k]);
}

/// The halves of `fresh_ok`: connection IDs (`drawn.rs`), path challenges (`challenged.rs`) and reset tokens.
proof fn lemma_all_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        crate::drawn::drawn_in(h, l),
        crate::challenged::chals_in(h, l),
        keyed_in(cfg, l),
    ensures
        all_fresh(h, cfg, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies (#[trigger] l.acts[i] matches Act::Sent { at, ps, .. } ==> forall|k: int|
        0 <= k < ps.len() ==> fresh_ok(h, cfg, l, at, #[trigger] ps[k])) by {
        if let Act::Sent { at, ps, .. } = l.acts[i] {
            assert forall|k: int| 0 <= k < ps.len() implies fresh_ok(h, cfg, l, at, #[trigger] ps[k]) by {
                assert(crate::drawn::ids_fresh(h, at, ps[k]));
                assert(crate::challenged::chals_fresh(h, l, at, ps[k]));
                assert(keyed(cfg, ps[k]));
            }
        }
    }
}

pub open spec fn lives_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& all_sent(h, cfg, ls)
    &&& ticks_told(h, ls)
    // each once, in order, and of clock reads there are: the turn an act is in is the last tick before it (`came.rs`)
    &&& forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j])
    &&& given_once(ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::wrote::said_all(#[trigger] ls[j]) && crate::wrote::out_formed(ls[j])
        && all_fresh(h, cfg, ls[j]) && crate::issued::ids_placed(h, ls[j])
        && crate::recs::acts_rec(h, ls[j].acts) && all_came(h, cfg, ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> acts_heard(h, cfg, #[trigger] ls[j])
    &&& crate::challenged::chals_apart(ls)
    &&& crate::issued::ranges_apart(ls)
}

/// The packets of every datagram the lives sent are those a connection of the run logged in the step that sent it, so they are the
/// ones `transmit_step` sealed into the bytes of that event (`sent_at`), not an account made up beside them.
#[verifier::opaque]
pub open spec fn acts_logged(run: Seq<SpecServer>, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| #![trigger ls[j].acts[i]]
        0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> (ls[j].acts[i] matches Act::Sent { at, ps, .. } ==> logged_in(run, at, ps))
}

pub open spec fn logged_in(run: Seq<SpecServer>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    exists|k: int, c: ConnId, m: int| 0 <= k < run.len() - 1 && #[trigger] logged_since(run[k], run[k + 1], c, m, at, ps)
}

/// One step of the run keeps `acts_logged`: the acts there were stay, and the new ones are what the step logged.
pub proof fn lemma_acts_logged(run: Seq<SpecServer>, k: int, w: World, w2: World)
    requires
        0 <= k < run.len() - 1,
        acts_logged(run, w.ls),
        grows(w.ls, w2.ls),
        sends_new(run[k], run[k + 1], w, w2),
    ensures
        acts_logged(run, w2.ls),
{
    reveal(acts_logged);
    assert forall|j: int, i: int| #![trigger w2.ls[j].acts[i]] 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() implies (w2.ls[j].acts[i] matches
        Act::Sent { at, ps, .. } ==> logged_in(run, at, ps)) by {
        if j < w.ls.len() && i < w.ls[j].acts.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(w2.ls[j].acts[i] == w.ls[j].acts[i]);
        }
    }
}

/// The connection in slot `c` at view `k` is the one that the step from view `b` made.
pub open spec fn made_at(run: Seq<SpecServer>, b: int, k: int, c: ConnId) -> bool {
    &&& 0 <= b < k < run.len()
    &&& !run[b].slots.contains_key(c)
    &&& forall|i: int| b < i <= k ==> (#[trigger] run[i]).slots.contains_key(c)
}

/// The first `n` acts of life `l`.
pub open spec fn upto(l: Life, n: int) -> Life {
    Life { acts: l.acts.take(n), ..l }
}

/// Life `l` is that of the connection in slot `c` at view `k`, made by the step from view `b`: it began with that step's datagram, and its
/// first acts have received, act for entry, all that the connection's log has at view `k`; and RFC 8446's server on them is the
/// connection's TLS (`ran::tls_at`). While the connection is open, its own recovery history is one RFC 9002 allows, of the
/// packets in flight that the life's first acts sent.
pub open spec fn conn_told(run: Seq<SpecServer>, h: Seq<Ev>, cfg: SpecConfig, l: Life, b: int, k: int, c: ConnId) -> bool {
    let q = run[k].slots[c].q;
    &&& made_at(run, b, k, c)
    &&& l.acts.len() > 0 && born(l) == run[b].hist.len()
    &&& l.tp == q.tls.tp && exists|n: int| 0 <= n <= l.acts.len() && #[trigger] told_by(h, cfg.chains, upto(l, n), q.log)
        && crate::ran::tls_at(h, cfg, upto(l, n), q)
    &&& q.h3s.conn.v_phase_spec() is Open ==> exists|n: int| #[trigger] rec_upto(h, l.acts, q.h3s.conn.ld, run[k].slots[c].addrs, n)
}

/// Every connection of views 0 to `m` has a life that received what it did. So no account leaves out what a connection logged.
#[verifier::opaque]
pub open spec fn conns_told(run: Seq<SpecServer>, m: int, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] run[k].slots.contains_key(c) ==> exists|j: int, b: int|
        0 <= j < ls.len() && #[trigger] conn_told(run, h, cfg, ls[j], b, k, c)
}

/// The step that made each connection there is at view `m` began the life it leads.
#[verifier::opaque]
pub open spec fn leads_told(run: Seq<SpecServer>, m: int, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> exists|b: int| #[trigger] made_at(run, b, m, c) && begun_as(run[b], w.ls[w.who[c]])
}

pub proof fn lemma_conns_boot(run: Seq<SpecServer>, w: World)
    requires
        first_view(run[0]),
        w.who == Map::<ConnId, int>::empty(),
    ensures
        conns_told(run, 0, run[0].hist, run[0].cfg, w.ls),
        leads_told(run, 0, w),
{
    reveal(conns_told);
    reveal(leads_told);
}

/// One step of the run keeps `leads_told`.
proof fn lemma_leads_next(run: Seq<SpecServer>, m: int, w: World, w2: World)
    requires
        0 <= m < run.len() - 1,
        leads_told(run, m, w),
        world_ok(run[m], w),
        world_ok(run[m + 1], w2),
        grows(w.ls, w2.ls),
        sends_new(run[m], run[m + 1], w, w2),
    ensures
        leads_told(run, m + 1, w2),
{
    reveal(leads_told);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies exists|b: int| #[trigger]
        made_at(run, b, m + 1, c) && begun_as(run[b], w2.ls[w2.who[c]]) by {
        assert(run[m + 1].slots.dom().contains(c));
        if w.who.contains_key(c) {
            let b = choose|b: int| #[trigger] made_at(run, b, m, c) && begun_as(run[b], w.ls[w.who[c]]);
            let (l, l2) = (w.ls[w.who[c]], w2.ls[w2.who[c]]);
            assert(life_grows(l, l2));
            assert(l.acts[0] == l2.acts[0]);
            assert(made_at(run, b, m + 1, c));
        } else {
            assert(!run[m].slots.dom().contains(c));
            assert(made_at(run, m, m + 1, c));
        }
    }
}

/// What a life is said to have received stays said of a longer one.
proof fn lemma_conn_grows(run: Seq<SpecServer>, s: SpecServer, w: World, j: int, h2: Seq<Ev>, cfg: SpecConfig, l2: Life, b: int, k: int, c: ConnId)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
        conn_told(run, s.hist, cfg, w.ls[j], b, k, c),
        s.hist.is_prefix_of(h2),
        life_grows(w.ls[j], l2),
    ensures
        conn_told(run, h2, cfg, l2, b, k, c),
{
    let (h, l) = (s.hist, w.ls[j]);
    let (r, addrs) = (run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs);
    if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
        let n = choose|n: int| #[trigger] rec_upto(h, l.acts, r, addrs, n);
        lemma_upto_on(s, w, j, h2, l2, r, addrs, n);
    }
    assert(l.acts[0] == l2.acts[0]);
    let log = run[k].slots[c].q.log;
    let q = run[k].slots[c].q;
    let n = choose|n: int| 0 <= n <= l.acts.len() && #[trigger] told_by(h, cfg.chains, upto(l, n), log) && crate::ran::tls_at(h, cfg, upto(l, n), q);
    assert(upto(l, n).acts =~= upto(l2, n).acts.take(n));
    lemma_told_idle(h, h2, cfg.chains, upto(l, n), upto(l2, n), log);
    crate::ran::lemma_tls_at_on(h, h2, cfg, upto(l, n), upto(l2, n), q);
    assert(told_by(h2, cfg.chains, upto(l2, n), log));
}

/// One step of the run keeps `conns_told`.
#[verifier::spinoff_prover]
pub proof fn lemma_conns_next(run: Seq<SpecServer>, m: int, w: World, w2: World)
    requires
        0 <= m < run.len() - 1,
        conns_told(run, m, run[m].hist, run[m].cfg, w.ls),
        leads_told(run, m, w),
        world_ok(run[m], w),
        sends_told(run[m + 1], w2),
        recs_told(run[m + 1], w2),
        run[m].hist.is_prefix_of(run[m + 1].hist),
        run[m + 1].cfg == run[m].cfg,
        grows(w.ls, w2.ls),
        sends_new(run[m], run[m + 1], w, w2),
    ensures
        conns_told(run, m + 1, run[m + 1].hist, run[m + 1].cfg, w2.ls),
        leads_told(run, m + 1, w2),
{
    lemma_leads_next(run, m, w, w2);
    reveal(conns_told);
    let (h, h2, cfg) = (run[m].hist, run[m + 1].hist, run[m].cfg);
    assert forall|k: int, c: ConnId| 0 <= k <= m + 1 && #[trigger] run[k].slots.contains_key(c) implies exists|j: int, b: int|
        0 <= j < w2.ls.len() && #[trigger] conn_told(run, h2, cfg, w2.ls[j], b, k, c) by {
        if k <= m {
            let (j, b) = choose|j: int, b: int| 0 <= j < w.ls.len() && #[trigger] conn_told(run, h, cfg, w.ls[j], b, k, c);
            assert(life_grows(w.ls[j], w2.ls[j]));
            lemma_conn_grows(run, run[m], w, j, h2, cfg, w2.ls[j], b, k, c);
        } else {
            reveal(leads_told);
            reveal(heard_ok);
            assert(w2.who.dom().contains(c));
            assert(w2.who.contains_key(c));
            let l = w2.ls[w2.who[c]];
            let b = choose|b: int| #[trigger] made_at(run, b, k, c) && begun_as(run[b], l);
            assert(upto(l, l.acts.len() as int).acts =~= l.acts);
            assert(upto(l, l.acts.len() as int) == l);
            crate::ran::lemma_tls_at(h2, cfg, l, run[k].slots[c].q);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_upto_now(run[k], w2, c);
            }
            assert(conn_told(run, h2, cfg, l, b, k, c));
        }
    }
}

/// What is proved of `accounts` so far: one clock, and lives that every clock read ticks and that own every datagram sent
/// but the Version Negotiation packets, the Retries and the Stateless Resets, each datagram one life's; every STREAM frame sent
/// is a piece of what its life wrote on the stream (`wrote.rs`); each life has a history of loss
/// recovery that RFC 9002 allows of the packets it sent, and an open connection's own is its life's (`recs.rs`); and what they sent and received is what the connections of a run of the server did
/// (`acts_logged`, `conns_told`): the lives are the run's own, all of them, whole and nothing else (`lives_are`), and each one's recovery history is its own connection's
/// (`recovered`).
#[verifier::opaque]
pub open spec fn accounted(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    &&& one_clock(h)
    &&& exists|run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>| #[trigger]
        server_ok_run(h, cfg, run, units) && #[trigger] lives_told(h, cfg, ls) && lives_are(run, units, ls)
            && crate::recovered::recovered(run, units, h, ls) && acts_logged(run, ls) && conns_told(run, run.len() - 1, h, cfg, ls)
}

/// The lives `r` that the server keeps account for its history.
pub proof fn lemma_accounted(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, r: crate::wrote::Led)
    requires
        crate::compose::explained(v, run, units),
        crate::wrote::lives_at(v, 4 * v.hist.len() as int, r),
        acts_logged(run, r.0.ls),
        conns_told(run, run.len() - 1, v.hist, v.cfg, r.0.ls),
        lives_are(run, units, r.0.ls),
        crate::recovered::recovered(run, units, v.hist, r.0.ls),
    ensures
        server_ok_run(v.hist, v.cfg, run, units),
        lives_told(v.hist, v.cfg, r.0.ls),
        accounted(v.hist, v.cfg),
{
    reveal(accounted);
    crate::master_proof::lemma_one_clock(v, run, units);
    reveal(crate::compose::explained);
    let w = r.0;
    crate::wrote::lemma_lives_apart(v, 4 * v.hist.len() as int, r);
    lemma_world_accounts(v, w);
    assert forall|j: int| 0 <= j < w.ls.len() implies all_fresh(v.hist, v.cfg, #[trigger] w.ls[j]) by {
        lemma_keyed(v.hist, v.cfg, run, units, w.ls, j);
        lemma_all_fresh(v.hist, v.cfg, w.ls[j]);
    }
    lemma_lives_heard(v, w);
    assert(lives_told(v.hist, v.cfg, w.ls));
}

} // verus!

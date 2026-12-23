//! The lives of a run, sent side (master clause B): over every run of the server there are lives (`lives.rs`) whose `Sent`
//! acts are, packet by packet, what each connection has sent (`v_out_log`), and every datagram of the history that was sent is
//! an act of one of them, a Version Negotiation packet, a Retry, or a Stateless Reset (`all_sent`).
#![allow(unused_imports)]
use vstd::imap::*;
use vstd::prelude::*;

use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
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

/// `h[at]` answers the datagram before it with no connection: a Version Negotiation packet, a Retry, or a Stateless Reset.
pub open spec fn stateless_at(h: Seq<Ev>, cfg: SpecConfig, at: int) -> bool {
    &&& at > 0 && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1])
    &&& {
        ||| rfc_version_negotiation(ev_data(h[at - 1])) == Some(ev_data(h[at]))
        ||| exists|c: Seq<u8>| #[trigger] retry_is(h[at - 1], h[at], cfg, c)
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
    forall|j: int, i: int| #![trigger w2.ls[j].acts[i]]
        0 <= j < w2.ls.len() && (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < w2.ls[j].acts.len() ==> (w2.ls[j].acts[i] matches
            Act::Sent { at, ps, .. } ==> old.hist.len() <= at && exists|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c)
            && w2.who[c] == j)
}

/// `ps` are the packets of the `m`th datagram connection `c` sent, none of `old`'s, and `at` is where in the history.
pub open spec fn logged_since(old: SpecServer, new: SpecServer, c: ConnId, m: int, at: int, ps: Seq<SpecOutPacket>) -> bool {
    &&& old.slots.contains_key(c) && new.slots.contains_key(c)
    &&& sent_log(old.slots[c].q).len() <= m < sent_log(new.slots[c].q).len()
    &&& at == old.hist.len() + m - sent_log(old.slots[c].q).len()
    &&& ps == sent_log(new.slots[c].q)[m]
}

/// No connection's log moved.
pub open spec fn logs_same(old: SpecServer, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> sent_log(new.slots[c].q) == sent_log(old.slots[c].q)
}

proof fn lemma_sents_more(a: Seq<Act>, xs: Seq<Act>)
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

proof fn lemma_sents_none(xs: Seq<Act>)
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
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> sent_log(new.slots[c].q) == sent_log(old.slots[c].q),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
{
    lemma_quiet(old, new, w);
    lemma_grows_refl(w.ls);
    lemma_all_sent_more(old.hist, new.hist, old.cfg, w.ls, w.ls);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies sents(w.ls[w.who[c]].acts) == sent_log(new.slots[c].q) by {
        assert(old.slots.dom().contains(c));
        assert(old.slots.contains_key(c));
    }
    w
}

/// A slot's step by which its connection sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_told_slot(old: SpecServer, new: SpecServer, w: World, c: ConnId) -> (w2: World)
    requires
        sends_told(old, w),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock) && !(new.hist[at] is Sent),
        sent_none(old.slots[c].q, new.slots[c].q),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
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
    w2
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
        let (l, xs) = (w.ls[w.who[c]], seq![Act::Gone]);
        assert(w.who.dom().contains(c));
        lemma_sents_more(l.acts, xs);
        lemma_sents_none(xs);
        assert(sents(l.acts) + Seq::<Seq<SpecOutPacket>>::empty() =~= sents(l.acts));
    }
    w2
}

/// The acts of a transmit unit: its datagrams `h[n]..`, each with the packets that the connection's log gained.
pub open spec fn sent_acts(n: int, q0: SpecQuicServer, q1: SpecQuicServer, k: int) -> Seq<Act> {
    let m = q0.h3s.conn.v_out_log().len() as int;
    Seq::new(k as nat, |i: int| Act::Sent { at: n + i, ps: q1.h3s.conn.v_out_log()[m + i].packets, gens: Seq::empty() })
}

/// From `w` to `w2` by a transmit unit on slot `c`: its life did `sent_acts`, and nothing else moved.
#[verifier::opaque]
pub open spec fn acts_sent(old: SpecServer, c: ConnId, new: SpecServer, w: World, w2: World) -> bool {
    let n = old.hist.len() as int;
    &&& w2.who == w.who && w.who.contains_key(c)
    &&& w2.ls == w.ls.update(w.who[c], more(w.ls[w.who[c]], sent_acts(n, old.slots[c].q, new.slots[c].q, new.hist.len() - n)))
}

/// A chain of `k` transmits adds `k` datagrams to the log.
proof fn lemma_chain_log(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[i].h3s.conn.v_out_log().len() == chain[0].h3s.conn.v_out_log().len() + i,
        chain[0].h3s.conn.v_out_log().is_prefix_of(chain[i].h3s.conn.v_out_log()),
    decreases i,
{
    if i > 0 {
        lemma_chain_log(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        lemma_sent_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
        let (a, b, c) = (chain[0].h3s.conn.v_out_log(), chain[i - 1].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(a =~= c.take(a.len() as int)) by {
            assert forall|j: int| 0 <= j < a.len() implies a[j] == c[j] by {
                assert(a[j] == b.take(a.len() as int)[j]);
            }
        }
    }
}

proof fn lemma_sents_sent(n: int, q0: SpecQuicServer, q1: SpecQuicServer, k: int, i: int)
    requires
        0 <= i <= k,
    ensures
        sents(sent_acts(n, q0, q1, k).take(i)) == Seq::new(i as nat, |j: int| q1.h3s.conn.v_out_log()[q0.h3s.conn.v_out_log().len() + j].packets),
    decreases i,
{
    let xs = sent_acts(n, q0, q1, k);
    let f = |j: int| q1.h3s.conn.v_out_log()[q0.h3s.conn.v_out_log().len() + j].packets;
    if i == 0 {
        assert(Seq::new(0nat, f) =~= Seq::<Seq<SpecOutPacket>>::empty());
    } else {
        lemma_sents_sent(n, q0, q1, k, i - 1);
        assert(xs.take(i).drop_last() =~= xs.take(i - 1));
        assert(xs.take(i).last() == xs[i - 1]);
        assert(Seq::new((i - 1) as nat, f).push(f(i - 1)) =~= Seq::new(i as nat, f));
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
        acts_sent(old, c, new, w, w2),
{
    reveal(acts_sent);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let (n, m) = (old.hist.len() as int, new.hist.len() as int);
    let k = m - n;
    let (q0, q1) = (old.slots[c].q, new.slots[c].q);
    lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, k);
    if chain[k + 1] != chain[k] {
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    let xs = sent_acts(n, q0, q1, k);
    let j = w.who[c];
    assert(w.who.dom().contains(c));
    assert(w.who.contains_key(c));
    assert(new.slots.dom() =~= old.slots.dom());
    assert(old.hist.is_prefix_of(new.hist));
    assert forall|at: int| n <= at < m implies !(#[trigger] new.hist[at] is Clock) by {
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, at - n));
    }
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
    assert(sents(w2.ls[j].acts) == sent_log(q1)) by {
        lemma_sents_more(l.acts, xs);
        lemma_sents_sent(n, q0, q1, k, k);
        assert(xs.take(k) =~= xs);
        let (a, b) = (q0.h3s.conn.v_out_log(), q1.h3s.conn.v_out_log());
        assert(sents(l.acts) == sent_log(q0));
        assert(sents(l.acts) + sents(xs) =~= sent_log(q1)) by {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                assert(a[i] == b.take(a.len() as int)[i]);
            }
        }
    }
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
    assert forall|e: int, i: int| #![trigger w2.ls[e].acts[i]] 0 <= e < w2.ls.len() && (if e < w.ls.len() { w.ls[e].acts.len() } else { 0 })
        <= i < w2.ls[e].acts.len() implies (w2.ls[e].acts[i] matches Act::Sent { at, ps, .. } ==> n <= at && exists|c: ConnId, m: int|
        #[trigger] logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c) && w2.who[c] == e) by {
        assert(e == j);
        let x = i - l.acts.len();
        assert(w2.ls[j].acts[i] == xs[x]);
        assert(logged_since(old, new, c, q0.h3s.conn.v_out_log().len() + x, n + x, xs[x]->Sent_ps));
    }
    w2
}

/// The life a datagram `h[n]` begins, with its first packet `p` opened, or refused with `code`.
spec fn first_life(n: int, off: nat, p: SpecPlain, code: Option<u64>) -> Life {
    Life {
        odcid: p.dcid,
        tp: Seq::empty(),
        out: Map::empty(),
        ids: IMap::empty(),
        chals: IMap::empty(),
        acts: seq![match code {
            None => Act::Opened { at: n, off, gen: 0, seen: 0, p },
            Some(code) => Act::Refused { at: n, off, gen: 0, seen: 0, p, code },
        }],
    }
}

/// What an accepted datagram makes: slot `r.0`, its connection having sent nothing, and the packet it begins with.
#[verifier::spinoff_prover]
proof fn lemma_accepted_first(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> (r: (ConnId, (SpecPlain,
    nat, Option<u64>)))
    requires
        accepted(old, d, from, now, rnd, new),
    ensures
        new.slots.contains_key(r.0) && !old.slots.contains_key(r.0) && units_frame(old, new, Some(r.0)),
        sent_log(new.slots[r.0].q) == Seq::<Seq<SpecOutPacket>>::empty(),
        first_packet(d, r.1.0, r.1.1, r.1.2),
{
    let kr = rand_keyed(rnd, old.cfg.reset_key);
    let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, kr, tp, Some(new.slots[c].q), ev)
            && units_frame(old, new, Some(c));
    let q = new.slots[c].q;
    lemma_sent_accept(d, 0, now, kr, tp, q, ev);
    assert(sent_log(q) =~= Seq::<Seq<SpecOutPacket>>::empty());
    (c, lemma_first_packet(d, 0, now, kr, tp, q, ev))
}

/// A slot made: its life begins with the first packet of the datagram that opens.
#[verifier::spinoff_prover]
proof fn lemma_told_born(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        accepted(old, d, from, now, rnd, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
{
    let (c, (p, off, code)) = lemma_accepted_first(old, d, from, now, rnd, new);
    assert(new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }));
    lemma_told_made(old, new, w, c, first_life(old.hist.len() as int, off, p, code))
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
        l.acts.len() == 1,
        l.out == Map::<u64, Seq<u8>>::empty(),
        l.chals == IMap::<(int, int), Addr>::empty(),
        l.ids == IMap::<u64, (int, int)>::empty(),
        l.acts[0] is Opened || l.acts[0] is Refused,
        born(l) == old.hist.len(),
        sent_log(new.slots[c].q) == Seq::<Seq<SpecOutPacket>>::empty(),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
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
    w2
}

/// A datagram to a connection there is.
#[verifier::spinoff_prover]
proof fn lemma_told_delivered(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World)
    -> (w2: World)
    requires
        sends_told(old, w),
        delivered(old, c, d, from, now, rnd, new),
        new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
{
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_sent_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_told_slot(old, new, w, c)
}

/// A client's Initial for no connection there is.
#[verifier::spinoff_prover]
proof fn lemma_told_initial(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        initial_ok(old, d, from, now, rnd, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
{
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    if new.hist == recv && new.slots == old.slots && units_frame(old, new, None) {
        lemma_told_quiet(old, new, w)
    } else if accepted(old, d, from, now, rnd, new) {
        lemma_told_born(old, d, from, now, rnd, new, w)
    } else {
        lemma_told_retry(old, d, from, now, rnd, new, w)
    }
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
proof fn lemma_told_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        bits_drawn(old.hist, rnd),
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
{
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    let n = old.hist.len() as int;
    assert(old.hist =~= recv.take(n));
    match route_spec(old.route, d) {
        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
            lemma_told_delivered(old, c, d, from, now, rnd, new, w)
        },
        SpecRoute::Reset(c) if old.slots.contains_key(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(
                old.slots[c].q,
                new.slots[c].q,
                tail,
                now,
                Seq::empty(),
                ev,
            ) && qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_sent_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_told_slot(old, new, w, c)
        },
        SpecRoute::NewInitial => lemma_told_initial(old, d, from, now, rnd, new, w),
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

/// A due timer, or a step of the backlog.
#[verifier::spinoff_prover]
proof fn lemma_told_timed(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_ok(old, u, new),
        u is Timer || u is Pump,
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        logs_same(old, new),
{
    match u {
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                    old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(old, new, Some(c));
            lemma_sent_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
            lemma_told_slot(old, new, w, c)
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
                    old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c));
            lemma_sent_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            lemma_told_slot(old, new, w, c)
        },
        _ => w,
    }
}

/// One unit.
#[verifier::spinoff_prover]
pub proof fn lemma_told_unit(old: SpecServer, u: Unit, new: SpecServer, w: World) -> (w2: World)
    requires
        sends_told(old, w),
        unit_ok(old, u, new),
        unit_turn(old, u),
    ensures
        sends_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, .. } ==> acts_sent(old, slot, new, w, w2),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            let at = choose|at: (int, int)| #[trigger] drew_at(old.hist, u, at);
            lemma_reset_drawn(old.hist, at.0, rnd);
            lemma_told_datagram(old, d, from, now, rnd, new, w)
        },
        Unit::Timer { .. } => lemma_told_timed(old, u, new, w),
        Unit::Pump { .. } => lemma_told_timed(old, u, new, w),
        Unit::Transmit { slot, now } => lemma_told_sent(old, slot, now, new, w),
        Unit::Observe { e } => if e is Clock {
            lemma_told_clock(old, e, new, w)
        } else {
            lemma_told_quiet(old, new, w)
        },
        Unit::Slot { c } => if new.slots.contains_key(c) {
            lemma_call_sent(old.slots[c].q, new.slots[c].q);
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
}

/// Every clock read of a life is an act of it, until it is over (`life_ok`).
pub open spec fn ticks_told(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int, at: int| 0 <= j < ls.len() && born(#[trigger] ls[j]) < at < h.len() && #[trigger] h[at] is Clock ==> until_tick(ls[j], at)
        is Some || (before_gone(ls[j]) matches Some(b) && b < at)
}

/// No datagram is an act of two lives (`accounts`).
pub open spec fn owned_once(ls: Seq<Life>) -> bool {
    forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[k].acts[m], at)]
        0 <= j < ls.len() && 0 <= k < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len() && takes(ls[j].acts[i], at) && takes(
            ls[k].acts[m],
            at,
        ) ==> j == k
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
    &&& owned_once(ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::wrote::said_all(#[trigger] ls[j]) && crate::wrote::out_formed(ls[j])
        && all_fresh(h, cfg, ls[j]) && crate::issued::ids_placed(h, ls[j])
        && crate::recs::acts_rec(h, ls[j].acts)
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
#[verifier::spinoff_prover]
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

/// What is proved of `accounts` so far: one clock, and lives that every clock read ticks and that own every datagram sent
/// but the Version Negotiation packets, the Retries and the Stateless Resets, each datagram one life's; every STREAM frame sent
/// is a piece of what its life wrote on the stream (`wrote.rs`); each life's loss recovery took only steps RFC 9002 allows, on
/// the packets it sent (`recs.rs`); and what they sent is what the connections of a run of the server did (`acts_logged`).
#[verifier::opaque]
pub open spec fn accounted(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    &&& one_clock(h)
    &&& exists|run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>| #[trigger]
        server_ok_run(h, cfg, run, units) && #[trigger] lives_told(h, cfg, ls) && acts_logged(run, ls)
}

pub proof fn lemma_accounted(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        crate::compose::explained(v, run, units),
    ensures
        accounted(v.hist, v.cfg),
{
    reveal(accounted);
    crate::master_proof::lemma_one_clock(v, run, units);
    reveal(crate::compose::explained);
    let w = crate::wrote::lemma_wrote_run(v.hist, v.cfg, run, units);
    lemma_world_accounts(v, w);
    assert forall|j: int| 0 <= j < w.ls.len() implies all_fresh(v.hist, v.cfg, #[trigger] w.ls[j]) by {
        lemma_keyed(v.hist, v.cfg, run, units, w.ls, j);
        lemma_all_fresh(v.hist, v.cfg, w.ls[j]);
    }
    assert(lives_told(v.hist, v.cfg, w.ls));
}

} // verus!

//! No packet number is used twice in one connection, and they rise as its life sent them (master clause B3, `master::numbers_rise`; RFC
//! 9000 §12.3); and the first of each space is 0 (`from_zero`; quic's `numbered`, `quictls::ends::lemma_numbered_transmit`). quic says it of
//! each connection's log after each transmit (`pn_inv`); a life sent what its connection logged (`logs_ok`),
//! and only a transmit adds to what a life sent. So by induction over the run it is so of every life, over or not.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::pn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::numbered;
#[cfg(verus_keep_ghost)]
use quic::conn::{lemma_pns_len, log_pns, packets_pns, pn_end, pns_built, pns_ok};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::ends::lemma_numbered_transmit;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

// =====================================================================================================================
// Numbers in a list
// =====================================================================================================================

/// The numbers of the packets of kind `k` in the datagrams `s`, in order.
pub open spec fn said_pns(s: Seq<Seq<SpecOutPacket>>, k: PacketKind) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        said_pns(s.drop_last(), k) + packets_pns(s.last(), k)
    }
}

pub open spec fn rising(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
}

/// The first is 0.
pub open spec fn from_zero(s: Seq<u64>) -> bool {
    s.len() > 0 ==> s[0] == 0
}

/// Of each kind, they rise from 0 on, and are no more than there may be (`pn_end`: below 1-RTT, what one key may seal).
#[verifier::opaque]
pub open spec fn all_rise(s: Seq<Seq<SpecOutPacket>>) -> bool {
    forall|k: PacketKind| rising(#[trigger] said_pns(s, k)) && from_zero(said_pns(s, k)) && said_pns(s, k).len() <= pn_end(k)
}

/// The same of the packets `s`.
pub open spec fn nums(s: Seq<Pkt>, k: PacketKind) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.last().k == k {
        nums(s.drop_last(), k).push(s.last().pn)
    } else {
        nums(s.drop_last(), k)
    }
}

/// A connection's log, read as the datagrams of a life.
pub proof fn lemma_log_nums(log: Seq<SpecOutDatagram>, k: PacketKind)
    ensures
        said_pns(log.map_values(|l: SpecOutDatagram| l.packets), k) == log_pns(log, k),
    decreases log.len(),
{
    let m = log.map_values(|l: SpecOutDatagram| l.packets);
    if log.len() > 0 {
        assert(m.drop_last() =~= log.drop_last().map_values(|l: SpecOutDatagram| l.packets));
        lemma_log_nums(log.drop_last(), k);
    }
}

proof fn lemma_nums_add(s: Seq<Pkt>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, k: PacketKind)
    ensures
        nums(s + ps.map_values(|p: SpecOutPacket| pkt_of(now, to, p)), k) == nums(s, k) + packets_pns(ps, k),
    decreases ps.len(),
{
    let m = ps.map_values(|p: SpecOutPacket| pkt_of(now, to, p));
    if ps.len() == 0 {
        assert(s + m =~= s);
        assert(nums(s, k) + packets_pns(ps, k) =~= nums(s, k));
    } else {
        let p = ps.drop_last();
        assert((s + m).drop_last() =~= s + p.map_values(|p: SpecOutPacket| pkt_of(now, to, p)));
        assert((s + m).last() == pkt_of(now, to, ps.last()));
        lemma_nums_add(s, now, to, p, k);
        assert(nums(s + m, k) =~= nums(s, k) + packets_pns(ps, k));
    }
}

/// The packets of a life's acts are those of its datagrams.
pub proof fn lemma_acts_nums(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    ensures
        nums(pkts(h, a), k) == said_pns(sents(a), k),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_acts_nums(h, a.drop_last(), k);
        if let Act::Sent { at, ps, .. } = a.last() {
            lemma_nums_add(pkts(h, a.drop_last()), ev_now(h[at]), ev_peer(h[at]), ps, k);
            assert(sents(a).drop_last() =~= sents(a.drop_last()));
        } else {
            assert(pkts(h, a) =~= pkts(h, a.drop_last()));
        }
    }
}

proof fn lemma_num_there(s: Seq<Pkt>, i: int) -> (m: int)
    requires
        0 <= i < s.len(),
    ensures
        0 <= m < nums(s, s[i].k).len() && nums(s, s[i].k)[m] == s[i].pn,
    decreases s.len(),
{
    let k = s[i].k;
    if i == s.len() - 1 {
        nums(s, k).len() - 1
    } else {
        let m = lemma_num_there(s.drop_last(), i);
        assert(nums(s, k)[m] == nums(s.drop_last(), k)[m]);
        m
    }
}

/// Rising numbers of a kind, said of the packets.
proof fn lemma_nums_rise(s: Seq<Pkt>, i: int, j: int)
    requires
        0 <= i < j < s.len(),
        s[i].k == s[j].k,
        rising(nums(s, s[i].k)),
    ensures
        s[i].pn < s[j].pn,
    decreases s.len(),
{
    let k = s[i].k;
    let p = s.drop_last();
    if j == s.len() - 1 {
        let m = lemma_num_there(p, i);
        assert(nums(s, k)[m] == s[i].pn);
        assert(nums(s, k)[nums(s, k).len() - 1] == s[j].pn);
    } else {
        assert(rising(nums(p, k))) by {
            assert forall|x: int, y: int| 0 <= x < y < nums(p, k).len() implies #[trigger] nums(p, k)[x] < #[trigger] nums(p, k)[y] by {
                assert(nums(s, k)[x] == nums(p, k)[x] && nums(s, k)[y] == nums(p, k)[y]);
            }
        }
        lemma_nums_rise(p, i, j);
    }
}

/// The numbers of a front are a front of the numbers.
proof fn lemma_nums_front(s: Seq<Pkt>, j: int, k: PacketKind)
    requires
        0 <= j < s.len(),
    ensures
        nums(s.take(j), k).len() <= nums(s, k).len(),
        s[j].k == k ==> nums(s.take(j), k).len() < nums(s, k).len() && nums(s, k)[nums(s.take(j), k).len() as int] == s[j].pn,
    decreases s.len(),
{
    let p = s.drop_last();
    if j == s.len() - 1 {
        assert(s.take(j) =~= p);
    } else {
        assert(s.take(j) =~= p.take(j));
        lemma_nums_front(p, j, k);
    }
}

proof fn lemma_nums_none(s: Seq<Pkt>, k: PacketKind)
    requires
        none_of(s, k),
    ensures
        nums(s, k).len() == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        assert(none_of(s.drop_last(), k)) by {
            assert forall|i: int| 0 <= i < s.drop_last().len() implies (#[trigger] s.drop_last()[i]).k != k by {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        lemma_nums_none(s.drop_last(), k);
    }
}

pub proof fn lemma_numbers_rise(h: Seq<Ev>, l: Life)
    requires
        all_rise(sents(l.acts)),
    ensures
        numbers_rise(h, l),
{
    let s = pkts(h, l.acts);
    assert forall|i: int, j: int| 0 <= i < j < s.len() && (#[trigger] s[i]).k == (#[trigger] s[j]).k implies s[i].pn < s[j].pn by {
        reveal(all_rise);
        lemma_acts_nums(h, l.acts, s[i].k);
        assert(rising(said_pns(sents(l.acts), s[i].k)));
        lemma_nums_rise(s, i, j);
    }
    assert(firsts_zero(s)) by {
        reveal(firsts_zero);
        assert forall|j: int| 0 <= j < s.len() && none_of(s.take(j), (#[trigger] s[j]).k) implies s[j].pn == 0 by {
            reveal(all_rise);
            let k = s[j].k;
            lemma_acts_nums(h, l.acts, k);
            assert(from_zero(said_pns(sents(l.acts), k)));
            lemma_nums_none(s.take(j), k);
            lemma_nums_front(s, j, k);
        }
    }
}

// =====================================================================================================================
// How many (master clause D4, in part: `master::room_kept`)
// =====================================================================================================================

/// A packet is one of its kind's.
proof fn lemma_packet_counts(ps: Seq<SpecOutPacket>, j: int)
    requires
        0 <= j < ps.len(),
    ensures
        packets_pns(ps, ps[j].kind).len() > 0,
    decreases ps.len(),
{
    if j < ps.len() - 1 {
        lemma_packet_counts(ps.drop_last(), j);
        assert(ps.drop_last()[j] == ps[j]);
    }
}

/// Act `i` and what came before it said no more numbers than all did.
proof fn lemma_said_upto(a: Seq<Act>, i: int, k: PacketKind)
    requires
        0 <= i < a.len(),
    ensures
        said_pns(sents(a.take(i)), k).len() + (if let Act::Sent { ps, .. } = a[i] {
            packets_pns(ps, k).len()
        } else {
            0
        }) <= said_pns(sents(a), k).len(),
    decreases a.len(),
{
    let b = a.drop_last();
    assert(sents(a) == sents(b) || (a.last() is Sent && sents(a).drop_last() =~= sents(b)));
    if i < b.len() {
        lemma_said_upto(b, i, k);
        assert(b.take(i) =~= a.take(i));
    } else {
        assert(a.take(i) =~= b);
    }
}

/// A key seals no more packets than are sent of its kind.
pub proof fn lemma_sealed_said(a: Seq<Act>, k: PacketKind, g: nat)
    ensures
        sealed(a, k, g) <= said_pns(sents(a), k).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_sealed_said(b, k, g);
        if let Act::Sent { ps, gens, .. } = a.last() {
            assert(sents(a).drop_last() =~= sents(b));
            if exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && gens[j] == g {
                let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && gens[j] == g;
                lemma_packet_counts(ps, j);
            }
        }
    }
}

pub proof fn lemma_count_nums(s: Seq<Pkt>, k: PacketKind)
    ensures
        count_of(s, k) == nums(s, k).len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_nums(s.drop_last(), k);
    }
}

pub proof fn lemma_room_kept(h: Seq<Ev>, l: Life)
    requires
        all_rise(sents(l.acts)),
        crate::worn::wires_kept(h, l.acts),
    ensures
        room_kept(h, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> room_for(h, l.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            let a = l.acts.take(i);
            assert forall|j: int| 0 <= j < ps.len() implies if (#[trigger] ps[j]).kind is OneRtt {
                &&& count_of(pkts(h, a), PacketKind::OneRtt) < quic::codes::PN_MAX
                &&& ev_data(h[at]).len() == quic::datagram::packets_len(ps) ==> wired(h, a, gens[j]) < quic::api_spec::p4d::conf_limit()
            } else {
                sealed(a, ps[j].kind, gens[j]) < quic::api_spec::p4d::conf_limit()
            } by {
                let k = ps[j].kind;
                lemma_packet_counts(ps, j);
                lemma_said_upto(l.acts, i, k);
                lemma_sealed_said(a, k, gens[j]);
                lemma_acts_nums(h, a, k);
                lemma_count_nums(pkts(h, a), k);
                assert(k is OneRtt ==> crate::worn::wire_room(h, a, at, ps, gens)) by {
                    reveal(crate::worn::wires_kept);
                }
                assert(said_pns(sents(l.acts), k).len() <= pn_end(k)) by {
                    reveal(all_rise);
                }
            }
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

pub open spec fn lives_rise(ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> all_rise(sents((#[trigger] ls[j]).acts))
}

/// The lives sent nothing more.
pub open spec fn none_sent(a: Seq<Life>, b: Seq<Life>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|j: int| 0 <= j < b.len() ==> sents((#[trigger] b[j]).acts) == if j < a.len() {
        sents(a[j].acts)
    } else {
        Seq::<Seq<SpecOutPacket>>::empty()
    }
}

/// What a connection logs of what it received is no datagram sent.
proof fn lemma_log_silent(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= k <= log.len(),
    ensures
        sents(log_acts(log, n, k, at, r, m)) == Seq::<Seq<SpecOutPacket>>::empty(),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_silent(log, n, k - 1, at, r, m);
        assert(log_acts(log, n, k, at, r, m).drop_last() =~= log_acts(log, n, k - 1, at, r, m) || !kept(log[k - 1]));
    }
}

proof fn lemma_silent(ls: Seq<Life>, j: int, xs: Seq<Act>)
    requires
        0 <= j < ls.len(),
        sents(xs) == Seq::<Seq<SpecOutPacket>>::empty(),
    ensures
        none_sent(ls, ls.update(j, more(ls[j], xs))),
{
    lemma_sents_more(ls[j].acts, xs);
    assert(sents(ls[j].acts) + sents(xs) =~= sents(ls[j].acts));
}

proof fn lemma_heard_silent(old: SpecServer, new: SpecServer, w: World, c: ConnId, at: int, r: int)
    requires
        world_ok(old, w),
        w.who.contains_key(c),
    ensures
        none_sent(w.ls, heard_next(old, new, w, c, at, r).ls),
{
    let j = w.who[c];
    let (x, y) = (old.slots[c].q.log, new.slots[c].q.log);
    assert(0 <= j < w.ls.len());
    lemma_log_silent(y, x.len() as int, y.len() as int, at, r, w.ls[j].acts.len());
    lemma_silent(w.ls, j, heard_more(w.ls[j], x, y, at, r));
}

/// Only a transmit adds to what a life sent, here before what HTTP/3 read and answered.
#[verifier::spinoff_prover]
proof fn lemma_moved_silent(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        !(u is Transmit),
    ensures
        none_sent(w.ls, moved_next(old, u, new, w).ls),
{
    reveal(moved_next);
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    assert forall|c: ConnId| old.slots.contains_key(c) implies w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    match u {
        Unit::Observe { e } => if e is Clock {
            let xs = seq![Act::Tick { at: n }];
            lemma_sents_none(xs);
            assert forall|j: int| 0 <= j < w.ls.len() implies sents((#[trigger] tick_next(old, w).ls[j]).acts) == sents(w.ls[j].acts) by {
                lemma_sents_more(w.ls[j].acts, xs);
                assert(sents(w.ls[j].acts) + sents(xs) =~= sents(w.ls[j].acts));
            }
        },
        Unit::Datagram { d, from, now, rnd } => match route_spec(old.route, d) {
            SpecRoute::Existing(c) => if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                lemma_heard_silent(old, new, w, c, n, r);
            },
            SpecRoute::NewInitial => if new.slots != old.slots {
                let q = new.slots[new_slot(old, new)].q;
                lemma_log_silent(q.log, 1, q.log.len() as int, n, r, 0);
            },
            _ => {},
        },
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            crate::fed_once::lemma_pumped(old, u, new);
            lemma_heard_silent(old, new, w, c, stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), r);
        },
        Unit::Slot { c } => if !new.slots.contains_key(c) {
            let xs = seq![Act::Gone { at: n }];
            lemma_sents_none(xs);
            lemma_silent(w.ls, w.who[c], xs);
        },
        _ => {},
    }
}

/// What the connection has logged starts at 0 after a transmit too: if that sent something, by the state it sent from; else it is as before.
#[verifier::spinoff_prover]
proof fn lemma_sent_from_zero(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, x: PacketKind)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        from_zero(said_pns(sent_log(old.slots[slot].q), x)),
    ensures
        from_zero(said_pns(sent_log(new.slots[slot].q), x)),
{
    let k = new.hist.len() - old.hist.len();
    let q = chain[k];
    if chain[k + 1] != q {
        lemma_sent_transmit(q, now, chain[k + 1], None, Seq::empty());
    }
    if k > 0 {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k - 1));
        assert(chain[k - 1 + 1] == q);
        lemma_numbered_transmit(chain[k - 1], now, q, Some(paths[k - 1]), ev_data(new.hist[old.hist.len() + k - 1]));
        let c = q.h3s.conn;
        lemma_unfold_v_out_log(c);
        lemma_log_nums(c.v_out_log(), x);
        assert(pns_built(log_pns(c.out_log, x), 0, c.v_sent(x).next_pn_spec())) by {
            reveal(numbered);
        }
    }
}

/// After a transmit, what the connection of its slot has logged rises.
#[verifier::spinoff_prover]
proof fn lemma_slot_rises(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        all_rise(sent_log(old.slots[slot].q)),
    ensures
        all_rise(sent_log(new.slots[slot].q)),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let q = new.slots[slot].q;
    assert(chain.last() == chain[k + 1]);
    assert(pn_inv(q.v_conn_spec())) by {
        reveal(transmit_step);
        if k > 0 && chain[k + 1] == chain[k] {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k - 1));
            assert(pn_inv(chain[k - 1 + 1].v_conn_spec()));
        } else {
            assert(transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()));
        }
    }
    let v = q.v_conn_spec();
    let log = q.h3s.conn.v_out_log();
    reveal(pn_inv);
    reveal(all_rise);
    assert forall|x: PacketKind| rising(#[trigger] said_pns(sent_log(q), x)) && from_zero(said_pns(sent_log(q), x)) && said_pns(sent_log(q), x).len() <= pn_end(
        x,
    ) by {
        assert(from_zero(said_pns(sent_log(old.slots[slot].q), x)));
        lemma_sent_from_zero(old, slot, now, new, chain, paths, x);
        lemma_log_nums(log, x);
        assert(v.v_sent(x).next_pn_spec() <= quic::conn::pn_end(x));
        assert(pns_ok(log_pns(v.v_out_log(), x), v.v_sent(x).next_pn_spec()));
        lemma_pns_len(log_pns(v.v_out_log(), x), v.v_sent(x).next_pn_spec());
    }
}

/// And with that.
pub proof fn lemma_unit_silent(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        !(u is Transmit),
    ensures
        none_sent(w.ls, acts_next(old, u, new, w).ls),
{
    lemma_moved_silent(old, u, new, w);
    crate::h3_told::lemma_moved(old, u, new, w);
    let (m, w2) = (moved_next(old, u, new, w), acts_next(old, u, new, w));
    assert forall|j: int| 0 <= j < w2.ls.len() implies sents((#[trigger] w2.ls[j]).acts) == sents(m.ls[j].acts) by {
        crate::h3_told::lemma_said_sents(m.ls[j], w2.ls[j]);
    }
}

/// One transmit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_rises(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Transmit,
        world_ok(old, w),
        unit_ok(old, u, new),
        logs_ok(old, w),
        logs_ok(new, acts_next(old, u, new, w)),
        lives_rise(w.ls),
    ensures
        lives_rise(acts_next(old, u, new, w).ls),
{
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
    let c = u->Transmit_slot;
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    assert(all_rise(sents(w.ls[w.who[c]].acts)));
    lemma_slot_rises(old, c, u->Transmit_now, new);
    assert(acts_next(old, u, new, w).who.contains_key(c));
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_rise_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_rise(led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_rise_upto(h, cfg, run, units, i);
        let (old, u, new, w) = (run[i], units[i], run[k], led_of(run, units, i).0);
        lemma_led_told(h, cfg, run, units, i);
        let w2 = acts_next(old, u, new, w);
        if u is Transmit {
            crate::begun::lemma_sends_at(h, cfg, run, units, i);
            lemma_transmit_rises(old, u, new, w);
        } else {
            lemma_unit_silent(old, u, new, w);
            assert(all_rise(Seq::<Seq<SpecOutPacket>>::empty())) by {
                reveal(all_rise);
            }
        }
        reveal(led_next);
        let ls = led_of(run, units, k).0.ls;
        assert forall|j: int| 0 <= j < ls.len() implies all_rise(sents((#[trigger] ls[j]).acts)) by {
            assert(ls[j].acts == w2.ls[j].acts);
        }
    }
}

} // verus!

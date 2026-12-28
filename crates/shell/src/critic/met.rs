//! Critic of `met_run::packets_met`: a packet that opened and that the server does not own up to.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::led_of;
use crate::master::*;
use crate::met_run::*;
use crate::opens_here::opens_under;
use crate::story::*;
use crate::theorem::*;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_met::{error_out, left_out, past_limit, unmet};

verus! {

/// None of the reasons is there: the connection goes on, under the integrity limit, the packet is to the ID of the datagram's first, and neither the packet nor one in error in its place was left
/// out for one of `dropped_for`'s reasons.
pub open spec fn no_excuse(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, off: nat, p: SpecPlain) -> bool {
    let (q, n, d, now) = (old.slots[c].q, new.slots[c].q, u->Datagram_d, u->Datagram_now);
    &&& n.h3s.conn.v_phase_spec() is Open
    &&& !past_limit(q, d, now)
    &&& !quic::api_spec::opened::passed_by(d, off)
    &&& forall|path: PathId, took: Seq<bool>, offs: Seq<nat>, stop: nat, i: int| !#[trigger] left_out(q, n, d, path, now, off, p, took, offs, stop, i)
    &&& forall|path: PathId, h: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat|
        #[trigger] error_out(q, n, d, path, now, h, took, offs, stop) ==> stop != off
}

/// Unit `k` gave slot `c` a datagram with a packet at `off` that opens as `p` under keys its life has, of a generation it tries; no later act of
/// the life has it, and there is no reason. The server lost it without a word.
pub proof fn lemma_lost_packet_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, c: ConnId, off: nat, g: nat, p: SpecPlain)
    requires
        0 <= k < y.units.len(),
        gave_to(y.run[k], y.units[k], c),
        ({
            let w = led_of(y.run, y.units, k).0;
            let (l, m) = (y.ls[w.who[c]], w.ls[w.who[c]].acts.len());
            let e = led_of(y.run, y.units, k + 1).0.ls[w.who[c]].acts.len();
            let (a, d) = (l.acts.take(m as int), y.units[k]->Datagram_d);
            &&& opens_under(h, cfg, l, a, d, off, g, p, false)
            &&& tries_it_here(h, cfg, y.run[k].slots[c].q, l, a, d, off, g, p.kind)
            &&& !act_since(l, m, e, y.run[k].hist.len() as int, p)
        }),
        no_excuse(y.run[k], y.units[k], y.run[k + 1], c, off, p),
    ensures
        !accounted_by(h, cfg, y),
{
    hide(server_ok_run);
    if accounted_by(h, cfg, y) {
        reveal(accounted_by);
        reveal(packets_met);
        let w = led_of(y.run, y.units, k).0;
        let (l, m) = (y.ls[w.who[c]], w.ls[w.who[c]].acts.len());
        let e = led_of(y.run, y.units, k + 1).0.ls[w.who[c]].acts.len();
        reveal(packets_ok);
        assert(packet_ok(h, cfg, y.run[k], y.units[k], y.run[k + 1], c, l, m, e, off, g, p, false));
        lemma_no_reason(y.run[k], y.units[k], y.run[k + 1], c, l, m, e, off, p);
    }
}

proof fn lemma_no_reason(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: nat, e: nat, off: nat, p: SpecPlain)
    requires
        no_excuse(old, u, new, c, off, p),
        !act_since(l, m, e, old.hist.len() as int, p),
    ensures
        !act_or_why(old, u, new, c, l, m, e, off, p, false),
{
    reveal(unmet);
}

/// None of the reasons of `excused_run::packets_answered` is there, by the acts of life `l` and the datagram: it goes to the ID of the datagram's first,
/// it is no odd Initial and not from elsewhere, and at no turn is it one to turn away.
pub open spec fn no_words(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: nat, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain) -> bool {
    &&& !crate::second_out::to_another(d, p.dcid)
    &&& !crate::reason_ids::odd_initial(l.acts, d, p)
    &&& p.kind is OneRtt || from == ev_peer(h[crate::master::born(l)])
    &&& forall|x: int| !#[trigger] crate::excused::turned_at(h, cfg, l, a, l.acts.take(e as int), d, from, off, p, x)
}

/// A packet that opens is not excused by one in error in front of it (`there`, at `x`): a server that ends its walk at that one, drops it for a duplicate, and says nothing of
/// the packets behind it is refused (RFC 9000 §12.2). The statement had that excuse, and our server needed it: docs/rca/2026-12-26-walk-before-the-gate.md.
pub proof fn lemma_behind_an_error_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: nat, d: Seq<u8>, from: Addr, x: nat, y: SpecPlain, off: nat, p: SpecPlain)
    requires
        x < off && crate::whys::there(h, cfg, l, a, d, x, y, true),
        no_words(h, cfg, l, a, e, d, from, off, p),
    ensures
        !crate::excused::excused(h, cfg, l, a, l.acts.take(e as int), d, from, off, p, false),
{
}

/// Nor was the life over after it.
pub open spec fn no_plea(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: nat, at: int, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain) -> bool {
    no_words(h, cfg, l, a, e, d, from, off, p) && !crate::master::was_over(h, cfg, l, e as int, at + 1)
}

/// The server lost the packet, and only its state could say why: the statement refuses it.
pub proof fn lemma_unexplained_packet_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, c: ConnId, off: nat, g: nat, p: SpecPlain)
    requires
        0 <= k < y.units.len(),
        gave_to(y.run[k], y.units[k], c),
        ({
            let w = led_of(y.run, y.units, k).0;
            let (l, m) = (y.ls[w.who[c]], w.ls[w.who[c]].acts.len());
            let e = led_of(y.run, y.units, k + 1).0.ls[w.who[c]].acts.len();
            let (a, d) = (l.acts.take(m as int), y.units[k]->Datagram_d);
            &&& m <= l.acts.len()
            &&& opens_under(h, cfg, l, a, d, off, g, p, false)
            &&& tries_it_here(h, cfg, y.run[k].slots[c].q, l, a, d, off, g, p.kind)
            &&& !act_since(l, m, e, y.run[k].hist.len() as int, p)
            &&& no_plea(h, cfg, l, a, e, y.run[k].hist.len() as int, d, y.units[k]->Datagram_from, off, p)
        }),
    ensures
        !accounted_by(h, cfg, y),
{
    hide(server_ok_run);
    if accounted_by(h, cfg, y) {
        reveal(accounted_by);
        reveal(crate::excused_run::packets_answered);
        let w = led_of(y.run, y.units, k).0;
        let (l, m) = (y.ls[w.who[c]], w.ls[w.who[c]].acts.len());
        let e = led_of(y.run, y.units, k + 1).0.ls[w.who[c]].acts.len();
        reveal(crate::excused_run::datagram_answered);
        assert(crate::excused_run::packet_answered(h, cfg, l, l.acts.take(m as int), e, y.run[k].hist.len() as int, y.units[k]->Datagram_d, y.units[k]->Datagram_from, off, p, false));
    }
}

/// The packet at `off` of the datagram `h[at]` opens under keys of life `l` that a server has to try, the life takes datagrams from there and goes on; no act
/// has the packet, and the acts show no reason. So wherever the acts of the datagram stand (`brought`).
pub open spec fn lost_silently(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain) -> bool {
    let (a, d, from) = (l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
    &&& !crate::master::was_over(h, cfg, l, m, at)
    &&& crate::master::progress::takes_from(h, a, from)
    &&& opens_under(h, cfg, l, a, d, off, g, p, false)
    &&& crate::heard_out::must_try(h, cfg, l, a, at, off, g, p.kind, p.pn)
    &&& !act_since(l, a.len(), e as nat, at, p)
    &&& no_plea(h, cfg, l, a, e as nat, at, d, from, off, p)
}

/// PATH_CHALLENGEs of another address `z` that wait for an answer are no excuse to drop a packet from `from`, whose own leave room: RFC 9000 §8.2.2 has a
/// server answer on the path a challenge came on. The count over all addresses that stood here before let a server with one busy path drop on the others.
pub proof fn lemma_full_elsewhere_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, from: Addr, z: Addr, off: nat, p: SpecPlain, x: int)
    requires
        z != from,
        crate::master::progress::echoes_due(h, b.take(x), z) >= quic::path::MAX_RESPONSES,
        crate::master::progress::echoes_due(h, b.take(x), from) + quic::api_spec::conn_vocab::v_count_ch(p.frames) <= quic::path::MAX_RESPONSES,
        !crate::reason_ids::astray(h, cfg, l, b.take(x), p),
        !crate::master::opened::was_opened(b.take(x), p.kind, p.pn),
        !crate::master::progress::full_record(h, b.take(x), p.kind, p.pn),
    ensures
        !crate::excused::turned_at(h, cfg, l, a, b, d, from, off, p, x),
{
}

/// A server that loses a packet of a datagram in the history without a word is refused by the history and its lives, whatever its state.
pub proof fn lemma_silent_loss_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, at: int, j: int, off: nat, g: nat, p: SpecPlain)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < y.ls.len(),
        !crate::master::unlucky_turn(h, y.ls, at),
        crate::master::until_tick(y.ls[j], crate::master::tick_of(h, at)) is Some,
        crate::master::dcid_of(ev_data(h[at])) matches Some(x) && crate::master::opened::names(h, cfg, y.ls[j], at, x),
        forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, y.ls[j], at, m, e) ==> lost_silently(h, cfg, y.ls[j], at, m, e, off, g, p),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        assert(crate::heard_out::all_heard_out(h, cfg, y.ls)) by {
            reveal(accounted_by);
        }
        lemma_loss_unheard(h, cfg, y.ls, at, j, off, g, p);
    }
}

proof fn lemma_loss_unheard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, off: nat, g: nat, p: SpecPlain)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < ls.len(),
        !crate::master::unlucky_turn(h, ls, at),
        crate::master::until_tick(ls[j], crate::master::tick_of(h, at)) is Some,
        crate::master::dcid_of(ev_data(h[at])) matches Some(x) && crate::master::opened::names(h, cfg, ls[j], at, x),
        forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, ls[j], at, m, e) ==> lost_silently(h, cfg, ls[j], at, m, e, off, g, p),
        crate::heard_out::all_heard_out(h, cfg, ls),
    ensures
        false,
{
    let l = ls[j];
    assert(crate::heard_out::heard_out(h, cfg, l, at)) by {
        reveal(crate::heard_out::all_heard_out);
    }
    reveal(crate::heard_out::heard_out);
    let (m, e) = choose|m: int, e: int| #[trigger]
        crate::heard_out::brought(h, l, at, m, e) && (crate::master::was_over(h, cfg, l, m, at) || !crate::master::progress::takes_from(h, l.acts.take(m), ev_peer(h[at]))
            || crate::heard_out::each_answered(h, cfg, l, at, m, e));
    assert(lost_silently(h, cfg, l, at, m, e, off, g, p));
    assert(crate::excused_run::packet_answered(h, cfg, l, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, false));
}

/// A server that moves with a client whose handshake is not complete: the datagram `h[at]` finds connection `j` open, with the keys of the handshake, and some act
/// of its life took a packet from another address than where it began (`!homebody`).
pub open spec fn moved_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, m: int) -> bool {
    &&& !crate::master::was_over(h, cfg, l, m, at) && !crate::early_home::grown(h, cfg, l, l.acts.take(m))
    &&& !crate::home::homebody(h, crate::received::at_read(h, z, at), ev_peer(h[crate::master::born(l)]))
}

/// Its lives refuse it.
#[verifier::spinoff_prover]
pub proof fn lemma_early_mover_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, at: int, j: int)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < y.ls.len(),
        !crate::master::unlucky_turn(h, y.ls, at),
        crate::master::until_tick(y.ls[j], crate::master::tick_of(h, at)) is Some,
        crate::master::dcid_of(ev_data(h[at])) matches Some(x) && crate::master::opened::names(h, cfg, y.ls[j], at, x),
        forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, y.ls[j], at, m, e) ==> moved_early(h, cfg, y.ls[j], y.whole()[j], at, m),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        assert(crate::early_home::all_early(h, cfg, y.ls, y.whole())) by {
            reveal(accounted_by);
        }
        assert(crate::early_home::early(h, cfg, y.ls[j], y.whole()[j], at)) by {
            reveal(crate::early_home::all_early);
        }
        reveal(crate::early_home::early);
    }
}

/// After the acts `a`, the last of them an open connection's, nothing has ended it: nobody closed it, no reset came, its time is not up, it has numbers
/// left, and connection IDs: the last packet had it retire none, or its client had not moved by then. And the acts give no reason to close.
pub open spec fn no_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& a.len() > 0 && crate::master::live_act(a.last()) && !crate::master::times_up(h, cfg, l, a)
    &&& forall|k: PacketKind, app: bool, c: u64| !#[trigger] crate::master::close_known(h, cfg, l, a, k, app, c)
    &&& !crate::master::end_told(h, a, at)
    &&& !(crate::master::told_retire(a) && crate::master::moved_by(h, l, at))
}

/// That such a life takes nothing in any more is no excuse.
pub proof fn lemma_deaf_is_not_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, at: int)
    requires
        0 <= m <= l.acts.len(),
        no_end(h, cfg, l, l.acts.take(m), at),
    ensures
        !crate::master::was_over(h, cfg, l, m, at),
{
    let a = l.acts.take(m);
    reveal(crate::master::was_over);
    reveal(crate::master::end_known);
    assert forall|n: int| !#[trigger] crate::master::end_shown(h, cfg, l, a, n) by {
        if crate::master::end_shown(h, cfg, l, a, n) {
            if n < a.len() {
                assert(crate::master::live_act(a[a.len() - 1]));
                assert(crate::master::works_on(a, n));
            }
            assert(a.take(n) =~= a);
        }
    }
}

/// Its client's datagrams, those before `h[at]`, came from `x`.
pub open spec fn home_by(h: Seq<Ev>, l: Life, at: int, x: Addr) -> bool {
    forall|e: int| 0 <= e < at && e < h.len() && (#[trigger] h[e]) is Recv && crate::master::came_for(h, l, e) ==> ev_peer(h[e]) == x
}

/// A server that goes silent after a packet that had it retire connection IDs, though its client had sent from one address alone: it has an ID left, as
/// the frame that asked brought one (RFC 9000 §19.15), so that is no reason, wherever the client goes later. The near case: the client
/// had sent from two addresses by then, and what it left may be used up on the other path (§9.5).
pub proof fn lemma_retired_at_home_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, at: int, x: Addr)
    requires
        0 < m <= l.acts.len(),
        crate::master::told_retire(l.acts.take(m)),
        crate::master::live_act(l.acts.take(m).last()) && !crate::master::times_up(h, cfg, l, l.acts.take(m)),
        forall|k: PacketKind, app: bool, c: u64| !#[trigger] crate::master::close_known(h, cfg, l, l.acts.take(m), k, app, c),
        !crate::master::end_told(h, l.acts.take(m), at),
    ensures
        home_by(h, l, at, x) ==> !crate::master::was_over(h, cfg, l, m, at),
        crate::master::moved_by(h, l, at) ==> crate::master::end_known(h, cfg, l, l.acts.take(m), at),
{
    if home_by(h, l, at, x) {
        assert(!crate::master::moved_by(h, l, at));
        lemma_deaf_is_not_over(h, cfg, l, m, at);
    }
    if crate::master::moved_by(h, l, at) {
        reveal(crate::master::end_known);
    }
}

/// A server that takes the first packet of the datagram a connection begins with, and loses another one of it, that opens under the client's first Initial
/// keys: the acts of that datagram (`birth_acts`) do not have it, nothing had ended the connection, and neither the acts nor the datagram says why.
pub open spec fn first_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, e: int, off: nat, p: SpecPlain) -> bool {
    &&& no_end(h, cfg, l, l.acts.take(e), at + 1)
    &&& !act_since(l, 0, e as nat, at, p)
    &&& !crate::first_out::first_reason(h, l, ev_data(h[at]), e, off, p, false)
}

/// Its history and its lives refuse it.
pub proof fn lemma_first_loss_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, at: int, j: int, off: nat, p: SpecPlain)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < y.ls.len(),
        y.ls[j].acts.len() > 0 && crate::master::born(y.ls[j]) == at,
        quictls::api_spec::qs_first::first_shows(ev_data(h[at]), off, p, false),
        forall|e: int| #[trigger] crate::first_out::birth_acts(y.ls[j], at, e) ==> first_lost(h, cfg, y.ls[j], at, e, off, p),
    ensures
        !accounted_by(h, cfg, y),
{
    let l = y.ls[j];
    if accounted_by(h, cfg, y) {
        assert(crate::first_out::first_heard(h, cfg, l, at)) by {
            assert(crate::first_out::all_first_heard(h, cfg, y.ls)) by {
                reveal(accounted_by);
            }
            reveal(crate::first_out::all_first_heard);
        }
        reveal(crate::first_out::first_heard);
        let d = ev_data(h[at]);
        let e = choose|e: int| #[trigger] crate::first_out::birth_acts(l, at, e) && (crate::master::was_over(h, cfg, l, e, at + 1) || forall|off: nat, p: SpecPlain, bad: bool| #[trigger]
            quictls::api_spec::qs_first::first_shows(d, off, p, bad) ==> !bad && act_since(l, 0, e as nat, at, p) || crate::first_out::first_reason(h, l, d, e, off, p, bad));
        assert(first_lost(h, cfg, l, at, e, off, p));
        lemma_deaf_is_not_over(h, cfg, l, e, at + 1);
    }
}

/// A server that goes deaf: from `h[at]` on it takes nothing in for a connection that nothing had ended, and says nothing.
pub open spec fn gone_deaf(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain) -> bool {
    let (a, d, from) = (l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
    &&& no_end(h, cfg, l, a, at) && no_end(h, cfg, l, l.acts.take(e), at + 1)
    &&& crate::master::progress::takes_from(h, a, from)
    &&& opens_under(h, cfg, l, a, d, off, g, p, false)
    &&& crate::heard_out::must_try(h, cfg, l, a, at, off, g, p.kind, p.pn)
    &&& !act_since(l, a.len(), e as nat, at, p)
    &&& no_words(h, cfg, l, a, e as nat, d, from, off, p)
}

/// Its history and its lives refuse it.
pub proof fn lemma_deaf_server_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, at: int, j: int, off: nat, g: nat, p: SpecPlain)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < y.ls.len(),
        !crate::master::unlucky_turn(h, y.ls, at),
        crate::master::until_tick(y.ls[j], crate::master::tick_of(h, at)) is Some,
        crate::master::dcid_of(ev_data(h[at])) matches Some(x) && crate::master::opened::names(h, cfg, y.ls[j], at, x),
        forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, y.ls[j], at, m, e) ==> gone_deaf(h, cfg, y.ls[j], at, m, e, off, g, p),
    ensures
        !accounted_by(h, cfg, y),
{
    let l = y.ls[j];
    assert forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, l, at, m, e) implies lost_silently(h, cfg, l, at, m, e, off, g, p) by {
        lemma_deaf_is_not_over(h, cfg, l, m, at);
        lemma_deaf_is_not_over(h, cfg, l, e, at + 1);
    }
    lemma_silent_loss_rejects(h, cfg, y, at, j, off, g, p);
}

/// A server that completes the handshake with `h[at]` and loses the 1-RTT packet behind the client's Finished: nothing had ended the connection, and at each
/// act of the datagram from which it might have been taken up (`x`), it opens, is to the datagram's own connection ID, is no act from then on, and has no excuse.
pub open spec fn second_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain) -> bool {
    &&& no_end(h, cfg, l, l.acts.take(m), at) && no_end(h, cfg, l, l.acts.take(e), at + 1)
    &&& crate::master::progress::takes_from(h, l.acts.take(m), ev_peer(h[at]))
    &&& !crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(m)) && crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(e))
    &&& p.kind is OneRtt && !crate::second_out::to_another(ev_data(h[at]), p.dcid)
    &&& forall|x: int|
        m <= x <= e && crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(x)) ==> #[trigger] lost_from(h, cfg, l, l.acts.take(x), at, e, off, g, p)
}

/// The packet might have been taken up after the acts `a` of `l`, and is neither an act up to `e` nor excused.
pub open spec fn lost_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, e: int, off: nat, g: nat, p: SpecPlain) -> bool {
    &&& opens_under(h, cfg, l, a, ev_data(h[at]), off, g, p, false)
    &&& crate::heard_out::must_try(h, cfg, l, a, at, off, g, p.kind, p.pn)
    &&& !act_since(l, a.len(), e as nat, at, p)
    &&& no_words(h, cfg, l, a, e as nat, ev_data(h[at]), ev_peer(h[at]), off, p)
}

/// Its history and its lives refuse it: before `second_out` they did not, as no key opens that packet when its datagram comes.
pub proof fn lemma_second_loss_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, at: int, j: int, off: nat, g: nat, p: SpecPlain)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < y.ls.len(),
        !crate::master::unlucky_turn(h, y.ls, at),
        crate::master::until_tick(y.ls[j], crate::master::tick_of(h, at)) is Some,
        crate::master::dcid_of(ev_data(h[at])) matches Some(x) && crate::master::opened::names(h, cfg, y.ls[j], at, x),
        forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, y.ls[j], at, m, e) ==> second_lost(h, cfg, y.ls[j], at, m, e, off, g, p),
    ensures
        !accounted_by(h, cfg, y),
{
    let l = y.ls[j];
    if accounted_by(h, cfg, y) {
        assert(crate::second_out::second_heard(h, cfg, l, at)) by {
            assert(crate::second_out::all_second_heard(h, cfg, y.ls)) by {
                reveal(accounted_by);
            }
            reveal(crate::second_out::all_second_heard);
        }
        lemma_second_unheard(h, cfg, l, at, off, g, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_second_unheard(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        crate::master::until_tick(l, crate::master::tick_of(h, at)) is Some,
        crate::master::dcid_of(ev_data(h[at])) matches Some(x) && crate::master::opened::names(h, cfg, l, at, x),
        forall|m: int, e: int| #[trigger] crate::heard_out::brought(h, l, at, m, e) ==> second_lost(h, cfg, l, at, m, e, off, g, p),
        crate::second_out::second_heard(h, cfg, l, at),
    ensures
        false,
{
    reveal(crate::second_out::second_heard);
    let (m, e) = choose|m: int, e: int| #[trigger]
        crate::heard_out::brought(h, l, at, m, e) && {
            ||| crate::master::was_over(h, cfg, l, m, at) || !crate::master::progress::takes_from(h, l.acts.take(m), ev_peer(h[at]))
            ||| crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(m)) || !crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(e))
            ||| crate::master::was_over(h, cfg, l, e, at + 1)
            ||| exists|x: int| #[trigger] crate::second_out::pass_from(h, cfg, l, at, m, x, e)
        };
    assert(second_lost(h, cfg, l, at, m, e, off, g, p));
    lemma_deaf_is_not_over(h, cfg, l, m, at);
    lemma_deaf_is_not_over(h, cfg, l, e, at + 1);
    let x = choose|x: int| #[trigger] crate::second_out::pass_from(h, cfg, l, at, m, x, e);
    lemma_no_pass(h, cfg, l, at, m, x, e, off, g, p);
}

/// No act of it is one from which it was taken up.
proof fn lemma_no_pass(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, x: int, e: int, off: nat, g: nat, p: SpecPlain)
    requires
        second_lost(h, cfg, l, at, m, e, off, g, p),
        crate::second_out::pass_from(h, cfg, l, at, m, x, e),
        0 <= m && e <= l.acts.len(),
    ensures
        false,
{
    let a = l.acts.take(x);
    lemma_pass_answers(h, cfg, l, at, m, x, e, off, g, p);
    lemma_lost_there(h, cfg, l, at, m, x, e, off, g, p);
    lemma_deaf_is_not_over(h, cfg, l, e, at + 1);
    lemma_not_answered(h, cfg, l, a, at, e, off, g, p);
}

/// What such an act says of the packet.
proof fn lemma_pass_answers(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, x: int, e: int, off: nat, g: nat, p: SpecPlain)
    requires
        crate::second_out::pass_from(h, cfg, l, at, m, x, e),
    ensures
        m <= x <= e,
        crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(x)),
        p.kind is OneRtt && !crate::second_out::to_another(ev_data(h[at]), p.dcid) && lost_from(h, cfg, l, l.acts.take(x), at, e, off, g, p)
            ==> crate::excused_run::packet_answered(h, cfg, l, l.acts.take(x), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, false),
{
}

/// And what the loss says of it.
proof fn lemma_lost_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, x: int, e: int, off: nat, g: nat, p: SpecPlain)
    requires
        second_lost(h, cfg, l, at, m, e, off, g, p),
        m <= x <= e,
        crate::master::handshake::hs_complete(h, cfg, l, l.acts.take(x)),
    ensures
        lost_from(h, cfg, l, l.acts.take(x), at, e, off, g, p),
        p.kind is OneRtt && !crate::second_out::to_another(ev_data(h[at]), p.dcid),
        no_end(h, cfg, l, l.acts.take(e), at + 1),
{
}

proof fn lemma_not_answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, e: int, off: nat, g: nat, p: SpecPlain)
    requires
        lost_from(h, cfg, l, a, at, e, off, g, p),
        !crate::master::was_over(h, cfg, l, e, at + 1),
        e >= 0,
    ensures
        !crate::excused_run::packet_answered(h, cfg, l, a, e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, false),
{
}

/// Life `l` was there when `h[at]` came, which ends in the reset token of an ID it had sent to; it was not over, and `h[at]` did not reset it.
pub open spec fn reset_passed(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int) -> bool {
    !was_over(h, cfg, l, m, at) && crate::reset_out::token_alone(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at])) && !crate::reset_out::reset_then(l, m, at)
}

/// A server that passes over a client's Stateless Reset (RFC 9000 §10.3.1) and goes on sending is refused: `reset_ok` judged the resets it owns up to, and
/// before `reset_out` nothing asked for the one it does not.
pub proof fn lemma_passed_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, at: int, j: int)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < y.ls.len(),
        !unlucky_turn(h, y.ls, at),
        crate::reset_out::names_nobody(h, y.ls, at),
        !crate::reset_out::given_elsewhere(h, y.ls, at, j),
        until_tick(y.ls[j], tick_of(h, at)) is Some && !gone_by(y.ls[j], at),
        forall|m: int| #[trigger] crate::reset_out::there_by(h, y.ls[j], at, m) ==> reset_passed(h, cfg, y.ls[j], at, m),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        assert(crate::reset_out::all_resets_heard(h, cfg, y.ls)) by {
            reveal(accounted_by);
        }
        lemma_reset_unheard(h, cfg, y.ls, at, j);
    }
}

proof fn lemma_reset_unheard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int)
    requires
        1 <= at < h.len() && h[at] is Recv,
        0 <= j < ls.len(),
        !unlucky_turn(h, ls, at),
        crate::reset_out::names_nobody(h, ls, at),
        !crate::reset_out::given_elsewhere(h, ls, at, j),
        until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at),
        forall|m: int| #[trigger] crate::reset_out::there_by(h, ls[j], at, m) ==> reset_passed(h, cfg, ls[j], at, m),
        crate::reset_out::all_resets_heard(h, cfg, ls),
    ensures
        false,
{
    let l = ls[j];
    assert(crate::reset_out::reset_heard(h, cfg, l, at)) by {
        reveal(crate::reset_out::all_resets_heard);
    }
    reveal(crate::reset_out::reset_heard);
    let m = choose|m: int| #[trigger]
        crate::reset_out::there_by(h, l, at, m) && (was_over(h, cfg, l, m, at) || !crate::reset_out::token_alone(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at]))
            || crate::reset_out::reset_then(l, m, at));
    assert(reset_passed(h, cfg, l, at, m));
}

} // verus!

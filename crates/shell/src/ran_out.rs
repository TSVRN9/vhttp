//! A datagram that takes of the records kept for probes, sent by a transmit that leaves its connection not open: the life
//! `home_fits::ran_out`. A poll of an open connection that gives a datagram leaves it open (RFC 9000 §10), so what ends it in the
//! unit is a limit: its packet numbers, at a poll that gives none, or the AEAD's, before a later poll (RFC 9001 §6.6).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead_worn::*;
use crate::attributed::{all_for, lemma_for_upto};
use crate::exact::*;
use crate::wrote::{led_at, lemma_led_step, lemma_wrote_upto};
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::outs::sends_told;
use crate::gens::{chain_acts, gens_told, lemma_chain_is, lemma_chain_told, lemma_slots_upto, slots_led};
use crate::gone_told::{lemma_logs_as, lemma_spent_acts, logs_as, run_told};
use crate::home_fits::{asks_path, ran_out, takes_reserve};
use crate::lives::*;
use crate::master::*;
use crate::outs::{sent_acts, sents};
use crate::received::lemma_lives_then;
use crate::sealed::{lemma_chain_dgram, unit_gens};
use crate::sent_shut::lemma_poll_shut;
use crate::blind::lemma_blind_packets;
use crate::recovered::chain_of;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::conn_step::conn_step_poll_transmit;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::h3s_compose::h3s_step_transmit;
use quic::api_spec::numbered::{lemma_end_count, spent_all, spent_count};
use quic::api_spec::p4d::{integ_limit, ku_close_at};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_kp::{qs_aead_close, qs_close_due};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_step::transmit_step;
use quictls::worn_out::*;
use quictls::api_spec::qs_rest::all_in;
use quictls::qsg::recs::last_dgram;

verus! {

/// The transmit sent a datagram that `takes_reserve`.
#[verifier::opaque]
pub open spec fn sent_data(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> bool {
    exists|v: int| 0 <= v < chain_acts(old, c, now, new).len() && takes_reserve((#[trigger] chain_acts(old, c, now, new)[v])->Sent_ps)
}

/// Unit `i`, a transmit of slot `c`, sent a datagram that `takes_reserve` and left the connection not open.
pub open spec fn cut_at(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    &&& units[i] is Transmit && units[i]->Transmit_slot == c
    &&& !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
    &&& sent_data(run[i], c, units[i]->Transmit_now, run[i + 1])
}

/// Of life `j`, which is `l`: every such unit of its slot shows it `ran_out`.
#[verifier::opaque]
pub open spec fn data_cut(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int) -> bool {
    forall|i: int, c: ConnId| 0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
        && #[trigger] cut_at(run, units, i, c) ==> ran_out(h, l)
}

/// What the calls of a transmit that cut show of its life: `a` before them, `xs` theirs.
#[verifier::opaque]
pub open spec fn cut_shown(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, xs: Seq<Act>, k: int, r: SpecQuicServer) -> bool {
    ||| pkts_by(h, o, j, h.len() as int) > integ_limit()
    ||| exists|n: int, g: nat| 0 <= n <= k && #[trigger] sealed(a + xs.take(n), PacketKind::OneRtt, g) >= ku_close_at()
    ||| spent_all(r.h3s.conn.v_out_log())
}

#[verifier::opaque]
pub open spec fn first_of(a: Seq<Act>, b: Seq<Act>) -> bool {
    a.is_prefix_of(b)
}

proof fn lemma_part_first(mid: Seq<Act>, a: Seq<Act>, xs: Seq<Act>, n: int, full: Seq<Act>)
    requires
        first_of(mid, full),
        mid == a + xs,
        0 <= n <= xs.len(),
    ensures
        (a + xs.take(n)).is_prefix_of(full),
{
    reveal(first_of);
    let b = a + xs.take(n);
    assert(full.take(b.len() as int) =~= mid.take(b.len() as int));
    assert(mid.take(b.len() as int) =~= b);
}

proof fn lemma_count_sealed(h: Seq<Ev>, a: Seq<Act>, g: nat)
    ensures
        sealed(a, PacketKind::OneRtt, g) <= count_of(pkts(h, a), PacketKind::OneRtt),
{
    crate::numbers::lemma_sealed_said(a, PacketKind::OneRtt, g);
    crate::numbers::lemma_acts_nums(h, a, PacketKind::OneRtt);
    crate::numbers::lemma_count_nums(pkts(h, a), PacketKind::OneRtt);
}

proof fn lemma_count_prefix(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        a.is_prefix_of(b),
    ensures
        count_of(pkts(h, a), k) <= count_of(pkts(h, b), k),
    decreases b.len(),
{
    if a.len() < b.len() {
        let d = b.drop_last();
        assert(a =~= d.take(a.len() as int));
        lemma_count_prefix(h, a, d, k);
        let (p, q) = (pkts(h, d), pkts(h, b));
        assert(p.is_prefix_of(q)) by {
            assert(q.take(p.len() as int) =~= p);
        }
        lemma_count_part(p, q, k);
    } else {
        assert(a =~= b);
    }
}

proof fn lemma_count_part(a: Seq<Pkt>, b: Seq<Pkt>, k: PacketKind)
    requires
        a.is_prefix_of(b),
    ensures
        count_of(a, k) <= count_of(b, k),
    decreases b.len(),
{
    if a.len() < b.len() {
        assert(a =~= b.drop_last().take(a.len() as int));
        lemma_count_part(a, b.drop_last(), k);
    } else {
        assert(a =~= b);
    }
}

proof fn lemma_packets_on(h: Seq<Ev>, l: Life, n: nat, m: nat)
    requires
        n <= m <= h.len(),
    ensures
        packets_for(h, l, n) <= packets_for(h, l, m),
    decreases m - n,
{
    if n < m {
        lemma_packets_on(h, l, n, (m - 1) as nat);
    }
}

/// One call of `transmit` that took an open connection to one that is not: by the AEAD's limit, or, giving nothing, by its numbers.
#[verifier::spinoff_prover]
proof fn lemma_cut_call(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer, now: u64, r: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        worn_told(h, o, j, a, q),
        gens_told(h, a, q),
        is_open(q),
        transmit_step(q, now, r, p, out),
        !is_open(r),
    ensures
        ({
            ||| pkts_by(h, o, j, h.len() as int) > integ_limit()
            ||| sealed(a, PacketKind::OneRtt, crate::master::gen_sent(a)) >= ku_close_at()
            ||| p is None && spent_all(r.h3s.conn.v_out_log())
        }),
{
    let v = quictls::api_spec::qs_kp::qs_updated(q, now, p is Some);
    if qs_close_due(v, now) {
        lemma_transmit_spent(q, now, r, p, out);
        assert(all_in(q.kp, q.log) && reach(q) <= pkts_by(h, o, j, h.len() as int) && (q.kp matches Some(k) ==> k.sent <= sealed(a,
            PacketKind::OneRtt, k.gen))) by {
            reveal(worn_told);
        }
        assert(tx_cause(q, v, r));
        if !(reach(q) > integ_limit() + quictls::api_spec::qs_acts::got_pkts(r.log).len()) {
            lemma_held_cause(h, a, q, r);
            let n = choose|n: u64| #[trigger] worn_held(a, r.log, r.tls.hs.phase is Complete, n);
        }
    } else {
        reveal(transmit_step);
        let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(v, m, now) && quictls::api_spec::qs_kp::qs_tx_kp(m, now, r, p, out);
        reveal(quictls::api_spec::qs_kp::qs_tx_kp);
        assert(m == v);
        let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, r.h3s, now, dg)
            && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
        reveal(h3s_step_transmit);
        let (b, c) = (m.h3s.conn, r.h3s.conn);
        assert(conn_step_poll_transmit(b, c, now, dg));
        lemma_unfold_v_send_ends(c, b, dg is Some);
        lemma_unfold_v_out_log(b);
        lemma_unfold_v_out_log(c);
        assert(c.v_phase_spec() is Closed && dg is None);
        lemma_end_count(b, c);
    }
}

/// From the `m`th call of unit `i` on, the connection open before it.
#[verifier::spinoff_prover]
proof fn lemma_cut_from(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, o: Map<int, int>, j: int,
    a: Seq<Act>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        chain_of(old, c, now, new) == (chain, paths),
        worn_told(old.hist, o, j, a, old.slots[c].q),
        gens_told(old.hist, a, old.slots[c].q),
        0 <= m <= new.hist.len() - old.hist.len(),
        is_open(chain[m]),
        !is_open(new.slots[c].q),
    ensures
        cut_shown(old.hist, o, j, a, chain_acts(old, c, now, new), new.hist.len() - old.hist.len(), new.slots[c].q),
    decreases new.hist.len() - old.hist.len() - m,
{
    let k = new.hist.len() - old.hist.len();
    let n0 = old.hist.len() as int;
    if m < k && is_open(chain[m + 1]) {
        lemma_cut_from(old, c, now, new, chain, paths, o, j, a, m + 1);
    } else {
        lemma_chain_worn(old, c, now, new, chain, paths, o, j, a, m);
        lemma_chain_told(old, c, now, new, chain, paths, a, m);
        let b = a + chain_acts(old, c, now, new).take(m);
        if m < k {
            assert(crate::theorem::sent_at(new.hist, n0, old.slots[c], now, paths, chain, m));
            lemma_cut_call(old.hist, o, j, b, chain[m], now, chain[m + 1], Some(paths[m]), ev_data(new.hist[n0 + m]));
        } else {
            assert(chain[k + 1] == new.slots[c].q);
            assert(chain[k + 1] != chain[k]);
            lemma_cut_call(old.hist, o, j, b, chain[m], now, chain[m + 1], None, Seq::empty());
        }
        let g = crate::master::gen_sent(b);
        if sealed(b, PacketKind::OneRtt, g) >= ku_close_at() {
            assert(sealed(a + chain_acts(old, c, now, new).take(m), PacketKind::OneRtt, g) >= ku_close_at());
        }
    }
    if !(m < k && is_open(chain[m + 1])) {
        reveal(cut_shown);
    }
}

proof fn lemma_sent_at_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit && units[i]->Transmit_slot == c,
    ensures
        sent_ok(run[i], c, units[i]->Transmit_now, run[i + 1]),
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
}

proof fn lemma_slot_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let (old, w) = (run[i], led_of(run, units, i).0);
            let j = w.who[c];
            &&& 0 <= j < w.ls.len()
            &&& worn_told(old.hist, w.owner, j, w.ls[j].acts, old.slots[c].q)
            &&& gens_told(old.hist, w.ls[j].acts, old.slots[c].q)
        }),
{
    hide(server_ok_run);
    hide(worn_told);
    hide(gens_told);
    crate::wrote::lemma_led_heard(h, cfg, run, units, i);
    lemma_slots_upto(h, cfg, run, units, i);
    reveal(slots_led);
    assert(led_of(run, units, i).0.who.dom().contains(c));
}

/// What unit `i`'s calls show, from the one that gave the datagram on.
#[verifier::spinoff_prover]
proof fn lemma_unit_shows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        units[i] is Transmit,
        units[i]->Transmit_slot == c,
        !is_open(run[i + 1].slots[c].q),
        sent_data(run[i], c, units[i]->Transmit_now, run[i + 1]),
    ensures
        ({
            let (old, new, w) = (run[i], run[i + 1], led_of(run, units, i).0);
            let j = w.who[c];
            &&& 0 <= j < w.ls.len()
            &&& cut_shown(old.hist, w.owner, j, w.ls[j].acts, chain_acts(old, c, units[i]->Transmit_now, new), new.hist.len() - old.hist.len(), new.slots[c].q)
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(worn_told);
    hide(gens_told);
    hide(takes_reserve);
    hide(pkts_by);
    hide(sealed);
    hide(sent_ok);
    hide(sends_chain);
    hide(chain_acts);
    hide(spent_all);
    hide(led_of);
    hide(integ_limit);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    let (j, now) = (w.who[c], u->Transmit_now);
    lemma_sent_at_unit(h, cfg, run, units, i, c);
    lemma_slot_of(h, cfg, run, units, i, c);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let v = lemma_data_open(old, c, now, new, chain, paths);
    lemma_cut_from(old, c, now, new, chain, paths, w.owner, j, w.ls[j].acts, v);
}

/// The call that gave the datagram was of an open connection.
#[verifier::spinoff_prover]
proof fn lemma_data_open(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>) -> (v: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        chain_of(old, c, now, new) == (chain, paths),
        sent_data(old, c, now, new),
    ensures
        0 <= v < new.hist.len() - old.hist.len(),
        is_open(chain[v]),
{
    reveal(sent_data);
    let xs = chain_acts(old, c, now, new);
    let v = choose|v: int| 0 <= v < xs.len() && takes_reserve((#[trigger] xs[v])->Sent_ps);
    let n0 = old.hist.len() as int;
    lemma_chain_dgram(old, c, now, new, chain, paths, v);
    assert(crate::theorem::sent_at(new.hist, n0, old.slots[c], now, paths, chain, v));
    lemma_poll_shut(chain[v], now, chain[v + 1], paths[v], ev_data(new.hist[n0 + v]));
    let d = last_dgram(chain[v + 1]);
    assert(xs[v]->Sent_ps == d.packets);
    assert(!quic::conn::only_close(d)) by {
        if quic::conn::only_close(d) {
            lemma_close_keeps(d.packets);
        }
    }
    v
}

/// ... as unit `i` shows it of its life.
#[verifier::spinoff_prover]
proof fn lemma_unit_lift(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, l: Life, j: int, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= j < ls.len(),
        same_life(ls[j], l),
        life_timed(h, ls[j]),
        life_timed(h, l),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        units[i] is Transmit && units[i]->Transmit_slot == c,
        0 <= j < led_of(run, units, i).0.ls.len(),
        cut_shown(run[i].hist, led_of(run, units, i).0.owner, j, led_of(run, units, i).0.ls[j].acts,
            chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1]), run[i + 1].hist.len() - run[i].hist.len(), run[i + 1].slots[c].q),
    ensures
        ran_out(h, l),
{
    hide(led_of);
    hide(server_ok_run);
    hide(run_ok);
    hide(pkts_by);
    hide(sealed);
    hide(chain_acts);
    hide(count_of);
    hide(packets_for);
    hide(run_told);
    hide(same_life);
    lemma_told(h, cfg, run, units, ls);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    lemma_unit_acts(h, cfg, run, units, i, j, c);
    lemma_same_pkts(h, ls[j], l);
    if pkts_by(old.hist, w.owner, j, old.hist.len() as int) > integ_limit() {
        lemma_lift_came(h, cfg, run, units, ls, l, j, i);
    } else if spent_all(new.slots[c].q.h3s.conn.v_out_log()) {
        lemma_lift_spent(h, cfg, run, units, ls, l, j, i + 1, c);
    } else {
        lemma_lift_keys(h, cfg, run, units, ls, l, j, i, c);
    }
}

/// A key sealed that many at some call of the unit.
#[verifier::spinoff_prover]
proof fn lemma_lift_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, l: Life, j: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        units[i] is Transmit,
        units[i]->Transmit_slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        cut_shown(run[i].hist, led_of(run, units, i).0.owner, j, led_of(run, units, i).0.ls[j].acts,
            chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1]), run[i + 1].hist.len() - run[i].hist.len(), run[i + 1].slots[c].q),
        !(pkts_by(run[i].hist, led_of(run, units, i).0.owner, j, run[i].hist.len() as int) > integ_limit()),
        !spent_all(run[i + 1].slots[c].q.h3s.conn.v_out_log()),
        0 <= j < ls.len() ==> pkts(h, ls[j].acts) == pkts(h, l.acts),
    ensures
        ran_out(h, l),
{
    hide(server_ok_run);
    hide(led_of);
    hide(chain_acts);
    hide(sealed);
    hide(count_of);
    hide(run_ok);
    hide(pkts_by);
    let a = led_of(run, units, i).0.ls[j].acts;
    let xs = chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1]);
    lemma_unit_acts(h, cfg, run, units, i, j, c);
    lemma_heads(h, cfg, run, units, ls, i + 1, j);
    reveal(cut_shown);
    let (n, g) = choose|n: int, g: nat| 0 <= n <= run[i + 1].hist.len() - run[i].hist.len() && #[trigger] sealed(a + xs.take(n), PacketKind::OneRtt, g) >= ku_close_at();
    let b = a + xs.take(n);
    let mid = led_of(run, units, i + 1).0.ls[j].acts;
    lemma_part_first(mid, a, xs, n, ls[j].acts);
    lemma_lift_sealed(h, l, ls[j].acts, b, g);
}

proof fn lemma_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
    ensures
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
{
    hide(server_ok_run);
    reveal(run_told);
}

proof fn lemma_same_pkts(h: Seq<Ev>, a: Life, b: Life)
    requires
        same_life(a, b),
    ensures
        pkts(h, a.acts) == pkts(h, b.acts),
{
    reveal(same_life);
    lemma_blind(h, a.acts);
    lemma_blind(h, b.acts);
}


/// The acts at view `k` are the first of the whole life's.
#[verifier::spinoff_prover]
proof fn lemma_heads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < ls.len(),
        first_of(led_of(run, units, k).0.ls[j].acts, ls[j].acts),
{
    hide(server_ok_run);
    hide(led_of);
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    reveal(first_of);
}

/// The unit adds its calls' acts to the life of its slot.
#[verifier::spinoff_prover]
proof fn lemma_unit_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        units[i]->Transmit_slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let w2 = led_of(run, units, i + 1).0;
            &&& j < w2.ls.len() && w2.who.contains_key(c) && w2.who[c] == j
            &&& w2.ls[j].acts == led_of(run, units, i).0.ls[j].acts + chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1])
        }),
        chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1]).len() == run[i + 1].hist.len() - run[i].hist.len(),
{
    hide(server_ok_run);
    let (old, u, new, r) = (run[i], units[i], run[i + 1], led_of(run, units, i));
    let w2 = led_of(run, units, i + 1).0;
    assert(led_of(run, units, i + 1) == led_next(old, u, new, place_of(run, units, i), r));
    crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_led_step(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i + 1);
    assert(sends_told(new, w2)) by {
        reveal(led_at);
    }
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && world_ok(old, r.0)) by {
        reveal(unit_at);
    }
    crate::causes::lemma_transmit_acts(old, u, new, place_of(run, units, i), r);
    assert(chain_acts(old, c, u->Transmit_now, new).len() == new.hist.len() - old.hist.len()) by {
        assert(old.hist.is_prefix_of(new.hist));
    }
}

proof fn lemma_lift_sealed(h: Seq<Ev>, l: Life, full: Seq<Act>, b: Seq<Act>, g: nat)
    requires
        sealed(b, PacketKind::OneRtt, g) >= ku_close_at(),
        b.is_prefix_of(full),
        pkts(h, full) == pkts(h, l.acts),
    ensures
        ran_out(h, l),
{
    lemma_count_sealed(h, b, g);
    lemma_count_prefix(h, b, full, PacketKind::OneRtt);
}

/// More packets than may fail to open came for it.
#[verifier::spinoff_prover]
proof fn lemma_lift_came(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, l: Life, j: int, i: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= j < ls.len(),
        same_life(ls[j], l),
        life_timed(h, ls[j]),
        life_timed(h, l),
        0 <= i < units.len(),
        pkts_by(run[i].hist, led_of(run, units, i).0.owner, j, run[i].hist.len() as int) > integ_limit(),
    ensures
        ran_out(h, l),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && forall|q: int| 0 <= q < ls.len() ==> ticks_ok(h, #[trigger] ls[q])) by {
        reveal(run_told);
    }
    let (old, o) = (run[i], led_of(run, units, i).0.owner);
    assert(old.hist.is_prefix_of(h)) by {
        crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    }
    let n = old.hist.len() as int;
    lemma_for_upto(h, cfg, run, units, i, ls);
    lemma_pkts_more(old.hist, h, o, o, j, n, n);
    lemma_pkts_for(h, ls, o, j, n);
    lemma_packets_on(h, ls[j], n as nat, h.len());
    lemma_blind_packets(h, ls[j], l, h.len());
}

/// Its numbers are used up, by the log at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_lift_spent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, l: Life, j: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        spent_all(run[k].slots[c].q.h3s.conn.v_out_log()),
        pkts(h, ls[j].acts) == pkts(h, l.acts),
    ensures
        ran_out(h, l),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let acts = led_of(run, units, k).0.ls[j].acts;
    let q = run[k].slots[c].q;
    lemma_end_logs(h, cfg, run, units, ls, k, c);
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    assert(acts.is_prefix_of(ls[j].acts));
    assert(sents(acts) == q.h3s.conn.v_out_log().map_values(|x: quic::datagram::SpecOutDatagram| x.packets)) by {
        reveal(logs_as);
    }
    lemma_spent_acts(h, acts, q.h3s.conn.v_out_log());
    let kind = choose|kind: PacketKind| #[trigger] count_of(pkts(h, acts), kind) >= spent_count(kind);
    lemma_count_prefix(h, acts, ls[j].acts, kind);
    assert(spent_count(kind) >= ku_close_at());
}

/// The connection's logs are its life's, at view `k`.
proof fn lemma_end_logs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        logs_as(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, run[k].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    lemma_logs_as(h, s, l, q);
}

/// No packet of a datagram of closes alone takes of the records kept for probes.
proof fn lemma_close_keeps(ps: Seq<quic::datagram::SpecOutPacket>)
    requires
        forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> #[trigger] ps[i].frames[j] is ConnectionClose,
    ensures
        !takes_reserve(ps),
{
    if takes_reserve(ps) {
        if asks_path(ps) {
            let i = choose|i: int| 0 <= i < ps.len() && crate::master::path_probe((#[trigger] ps[i]).frames);
            let fs = ps[i].frames;
            assert(crate::master::path_probe(fs));
        } else {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(quic::frame::SpecFrame::HandshakeDone);
            let j = choose|j: int| 0 <= j < ps[i].frames.len() && ps[i].frames[j] == quic::frame::SpecFrame::HandshakeDone;
            assert(ps[i].frames[j] is ConnectionClose);
        }
    }
}

proof fn lemma_cut_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        cut_at(run, units, i, c),
    ensures
        units[i] is Transmit && units[i]->Transmit_slot == c,
        ({
            let (old, new, w) = (run[i], run[i + 1], led_of(run, units, i).0);
            let j = w.who[c];
            &&& 0 <= j < w.ls.len()
            &&& cut_shown(old.hist, w.owner, j, w.ls[j].acts, chain_acts(old, c, units[i]->Transmit_now, new), new.hist.len() - old.hist.len(), new.slots[c].q)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_unit_shows(h, cfg, run, units, i, c);
}

/// Every transmit of life `j` that shows it.
pub proof fn lemma_data_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, l: Life, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= j < ls.len(),
        same_life(ls[j], l),
        life_timed(h, ls[j]),
        life_timed(h, l),
    ensures
        data_cut(h, run, units, l, j),
{
    reveal(data_cut);
    assert forall|i: int, c: ConnId| 0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
        && #[trigger] cut_at(run, units, i, c) implies ran_out(h, l) by {
        lemma_cut_unit(h, cfg, run, units, ls, i, c);
        lemma_unit_lift(h, cfg, run, units, ls, l, j, i, c);
    }
}

} // verus!

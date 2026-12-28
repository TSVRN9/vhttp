//! The full-table ground along the datagrams of one `transmit` (`tabled`), apart so that each module's solver holds only its own.
use vstd::prelude::*;
use crate::aead_worn::lemma_slot_called;
use crate::amps::{lemma_amps_upto, lemma_chain_amp, amp_told, amps_told, slot_amp};
use crate::blind_rest::{lemma_broken, lemma_discarded, lemma_folds, lemma_may, alike};
use crate::closing_frame::acts_so;
use crate::echo_from::echoes_by;
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::grounds::{ground, lemma_unit_grounds, sends_grounded};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::reasons::{lemma_began, lemma_ground_why, lemma_reason_judged};
use crate::sealed::{lemma_chain_dgram, unit_gens};
use crate::strip::{is_rec, starts, strip};
use crate::theorem::*;
use crate::woven::{acts_grow, lemma_wholes_upto, put, put_all, whole, whole_next, whole_of, whole_one, wholes};
use quic::api::recovery::{MAX_RECORDS, rec_has_backlog};
use quic::api_spec::p9c::close_frame_spec;
use quic::codes::{APPLICATION_ERROR, CONNECTION_ID_LIMIT_ERROR, INTERNAL_ERROR};
use quic::conn::{conn_table_stuck, owed_ch};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api::*;
use quictls::api_spec::qs_kp::qs_updated;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::worn_out::pkts_from;
use quictls::qsg::recs::last_dgram;
use quictls::why_known::{lemma_accept_known, lemma_close_by, lemma_spend_step, lemma_transmit_known, lemma_why_more, reason_by, reasoned_by, why_so};
use crate::tabled::{lemma_tracked_more, lemma_sends_decide, lemma_full_grows, lemma_life_here, lemma_sent_so_far, lemma_only_closes_at, lemma_closed_keeps, lemma_unit_acts};

verus! {

/// Both lists of acts of a life have a full table: the plain `la`, of the life `l`, and the whole `wa`, of `m`.
#[verifier::opaque]
pub open spec fn both_full(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>) -> bool {
    full_table(h, cfg, l, la) && full_table(h, cfg, m, wa)
}

/// A full table stays one while the unit's next datagram has only closes.
#[verifier::spinoff_prover]
pub proof fn lemma_full_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, y: int)
    requires
        both_full(h, cfg, l, m, a + xs.take(y), b + xs.take(y)),
        0 <= y < xs.len(),
        xs[y] matches Act::Sent { ps, .. } && only_closes(ps),
    ensures
        both_full(h, cfg, l, m, a + xs.take(y + 1), b + xs.take(y + 1)),
{
    reveal(both_full);
    let (a1, b1, a2, b2) = (a + xs.take(y), b + xs.take(y), a + xs.take(y + 1), b + xs.take(y + 1));
    assert(a1 =~= a2.take(a1.len() as int));
    assert(b1 =~= b2.take(b1.len() as int));
    assert forall|i: int| a1.len() <= i < a2.len() implies ((#[trigger] a2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        assert(a2[i] == xs[y]);
    }
    assert forall|i: int| b1.len() <= i < b2.len() implies ((#[trigger] b2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        assert(b2[i] == xs[y]);
    }
    lemma_full_grows(h, cfg, l, a1, a2);
    lemma_full_grows(h, cfg, m, b1, b2);
}

/// One `transmit` keeps `why_so` where `t` says whether the table was full before it: a stuck table makes it so.
#[verifier::spinoff_prover]
pub proof fn lemma_step_why(p: SpecQuicServer, now: u64, q: SpecQuicServer, path: Option<PathId>, out: Seq<u8>, t: bool, t2: bool)
    requires
        transmit_step(p, now, q, path, out),
        why_so(false, (true, t), p),
        conn_table_stuck(p.h3s.conn) ==> t,
        // a connection found open and not stuck needs no full table for what it does; one closed or stuck keeps it
        !(p.h3s.conn.v_phase_spec() is Open) || conn_table_stuck(p.h3s.conn) ==> (t ==> t2),
    ensures
        why_so(false, (true, t2), q),
{
    if p.h3s.conn.v_phase_spec() is Open && !conn_table_stuck(p.h3s.conn) {
        assert(why_so(false, (true, false), p)) by {
            reveal(why_so);
        }
        lemma_transmit_known(false, (true, false), p, now, q, path, out);
        lemma_why_more(false, (true, false), (true, t2), q);
    } else {
        lemma_transmit_known(false, (true, t), p, now, q, path, out);
        lemma_why_more(false, (true, t), (true, t2), q);
    }
}

/// What `sends_chain` says of the chain's shape, apart: its quantifier over every send is dear to a solver that unfolds it.
#[verifier::spinoff_prover]
pub proof fn lemma_shape(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
    ensures
        ({
            let k = new.hist.len() - old.hist.len();
            &&& paths.len() == k && chain.len() == k + 2
            &&& chain[0] == old.slots[c].q && chain.last() == new.slots[c].q
            &&& (k > 0 && chain[k + 1] == chain[k]) || transmit_step(chain[k], now, chain[k + 1], None, Seq::empty())
            &&& forall|x: int| 0 <= x < k ==> #[trigger] sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, x)
        }),
{
}

/// Send `i` of a chain is one `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_one_step(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, i: int)
    requires
        sent_at(h, n0, s0, now, paths, chain, i),
    ensures
        transmit_step(chain[i], now, chain[i + 1], Some(paths[i]), ev_data(h[n0 + i])),
{
}

/// Where the glue finds the table stuck, both lists of acts so far are full.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_echo(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int) -> (x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
    ensures
        ({
            let (j, xs) = (led_of(run, units, n).0.who[c], chain_acts(run[n], c, now, run[n + 1]).take(m));
            &&& echoes_due(h, led_of(run, units, n).0.ls[j].acts + xs, x) > 0
            &&& tracked(h, cfg, ls[j], whole_of(run, units, n)[j] + xs) >= MAX_RECORDS
        }),
{
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    let k = new.hist.len() - old.hist.len();
    let v = chain[m].h3s.conn;
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
        reveal(run_ok);
    }
    assert(sent_ok(old, c, now, new) && old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h)) by {
        reveal(server_ok_run);
        crate::taken::lemma_prefix(h, cfg, run, units, n + 1);
    }
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    let j = w.who[c];
    assert(crate::home_rtt::tps_as(led_of(run, units, units.len() as int).0, ls)) by {
        reveal(lives_are);
    }
    crate::resting::lemma_tps_back(h, cfg, run, units, ls, n, units.len() as int);
    let gs = unit_gens(old, c, now, new);
    let xs = chain_acts(old, c, now, new);
    let ys = sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, gs);
    lemma_sent_so_far(old, c, now, new, chain, paths, m);
    assert(ys == xs.take(m));
    // the records
    crate::table_at::lemma_tracked_chain(h, cfg, ls, run, units, n, c, now, chain, paths, gs, m);
    let r = v.ld.now_state().v;
    assert(r.records_total >= MAX_RECORDS && !rec_has_backlog(r)) by {
        }
    assert(r.records_total == r.space_count[0] + r.space_count[1] + r.space_count[2]) by {
        reveal_with_fuel(quic::api::recovery::stale_left_s, 1);
    }
    let l = ls[j];
    let mm = whole(run, units, ls)[j];
    let (a0, b0) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    let (a, b) = (a0 + ys, b0 + ys);
    // the echo, by the acts
    lemma_amps_upto(h, cfg, run, units, n);
    assert(slot_amp(h, old, w, c)) by {
        reveal(amps_told);
    }
    lemma_shape(old, c, now, new, chain, paths);
    lemma_chain_amp(h, w.owner, j, old.hist.len() as int, new.hist, old.slots[c], now, paths, chain, k, a0, gs, m);
    let am = old.slots[c].addrs;
    assert(echoes_by(h, a, v, am)) by {
        reveal(amp_told);
    }
    let p = choose|p: PathId| #[trigger] owed_ch(v, p) > 0;
    reveal(crate::echo_from::echoes_by);
    assert(am.contains_key(p));
    let x = am[p];
    assert(echoes_due(h, a, x) > 0);
    assert(tracked(h, cfg, l, b) >= MAX_RECORDS);
    x
}

/// Where the glue finds the table stuck, both lists of acts so far are full.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
    ensures
        ({
            let (j, xs) = (led_of(run, units, n).0.who[c], chain_acts(run[n], c, now, run[n + 1]).take(m));
            both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs, whole_of(run, units, n)[j] + xs)
        }),
{
    reveal(both_full);
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    let x = lemma_stuck_echo(h, cfg, run, units, ls, n, c, now, chain, paths, m);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    let j = w.who[c];
    let gs = unit_gens(old, c, now, new);
    let ys = sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, gs);
    lemma_sent_so_far(old, c, now, new, chain, paths, m);
    let l = ls[j];
    let mm = whole(run, units, ls)[j];
    let (a0, b0) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    let (a, b) = (a0 + ys, b0 + ys);
    // whole and plain agree but for recovery's
    crate::woven::lemma_wholes_upto(h, cfg, run, units, n, n);
    crate::plain::lemma_plain_upto(h, cfg, run, units, n);
    lemma_life_here(h, cfg, run, units, ls, n, c);
    assert(crate::woven::plain_acts(a0)) by {
        reveal(crate::plain::all_plain);
    }
    assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]) is Sent by {}
    lemma_full_both(h, cfg, l, mm, a0, b0, ys, x);
}

/// Plain acts and whole ones, after datagrams sent: an echo owed by the one and a table full by the other are both of each.
#[verifier::spinoff_prover]
pub proof fn lemma_full_both(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life, a0: Seq<Act>, b0: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        alike(l, mm, a0, b0),
        a0.len() > 0 && b0.len() > 0 && starts(a0) && starts(b0),
        crate::woven::plain_acts(a0),
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Sent,
        echoes_due(h, a0 + ys, x) > 0,
        tracked(h, cfg, l, b0 + ys) >= MAX_RECORDS,
    ensures
        full_table(h, cfg, l, a0 + ys),
        full_table(h, cfg, mm, b0 + ys),
{
    let (a, b) = (a0 + ys, b0 + ys);
    crate::woven::lemma_strip_cat(a0, ys);
    crate::woven::lemma_strip_cat(b0, ys);
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        assert(a[0] == a0[0]);
        assert(b[0] == b0[0]);
    }
    assert(alike(l, mm, b, b) && alike(l, l, b, a) && alike(l, mm, a, b));
    lemma_tracked_more(h, cfg, l, mm, b, b);
    assert(forall|kd: PacketKind, pn: u64| !is_acked(a0, kd, pn) && !is_lost(a0, kd, pn)) by {
        reveal(crate::woven::plain_acts);
    }
    lemma_sends_decide(a0, ys);
    lemma_tracked_more(h, cfg, l, l, b, a);
    lemma_folds(h, cfg, l, mm, a, b);
    assert(echoes_due(h, b, x) == echoes_due(h, a, x));
    assert(a.take(a.len() as int) =~= a && b.take(b.len() as int) =~= b);
    assert(full_at(h, cfg, l, a, a.len() as int));
    assert(full_at(h, cfg, mm, b, b.len() as int));
}

/// The states of the unit: `why_so` holds at each, with the table full, or not, by the acts so far.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(m),
                whole_of(run, units, n)[j] + xs.take(m))), chain[m])
        }),
    decreases m,
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let (l, mm, a, b) = (ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        lemma_shape(old, c, now, new, chain, paths);
        assert(a + xs.take(0) =~= a && b + xs.take(0) =~= b);
    } else {
        let y = m - 1;
        lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, y);
        let t = both_full(h, cfg, l, mm, a + xs.take(y), b + xs.take(y));
        let t2 = both_full(h, cfg, l, mm, a + xs.take(m), b + xs.take(m));
        let h0 = old.hist.len() as int;
        let out = ev_data(new.hist[h0 + y]);
        lemma_shape(old, c, now, new, chain, paths);
        assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, y));
        lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, y);
        lemma_sent_so_far(old, c, now, new, chain, paths, m);
        lemma_chain_dgram(old, c, now, new, chain, paths, y);
        let (p, q) = (chain[y], chain[m]);
        if conn_table_stuck(p.h3s.conn) {
            lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, y);
        }
        if !(p.h3s.conn.v_phase_spec() is Open) || conn_table_stuck(p.h3s.conn) {
            lemma_only_closes_at(old, c, now, new, chain, paths, y);
            if t {
                lemma_full_on(h, cfg, l, mm, a, b, xs, y);
            }
        }
        lemma_step_why(p, now, q, Some(paths[y]), out, t, t2);
    }
}

/// A datagram with a close is sent by a connection with a reason, by the table full before it.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_reasoned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= i < run[n + 1].hist.len() - run[n].hist.len(),
        has_close(chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps),
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            reasoned_by((true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(i),
                whole_of(run, units, n)[j] + xs.take(i))), chain[i + 1])
        }),
{
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let xs = chain_acts(old, c, now, new);
    let t = both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(i), whole_of(run, units, n)[j] + xs.take(i));
    lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, i);
    if conn_table_stuck(chain[i].h3s.conn) {
        lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, i);
    }
    let h0 = old.hist.len() as int;
    lemma_shape(old, c, now, new, chain, paths);
    assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, i));
    lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, i);
    lemma_chain_dgram(old, c, now, new, chain, paths, i);
    lemma_sent_so_far(old, c, now, new, chain, paths, i + 1);
    assert(xs[i] == sent_acts(h0, old.slots[c].q, chain[i + 1], i + 1, unit_gens(old, c, now, new))[i]) by {
        assert(xs.take(i + 1)[i] == xs[i]);
    }
    assert(chain[i + 1].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + i + 1) by {
        crate::outs::lemma_chain_log(new.hist, h0, old.slots[c], now, paths, chain, new.hist.len() - h0, i + 1);
    }
    let q = chain[i + 1];
    lemma_has_close(q.h3s.conn.v_out_log().last(), xs[i]->Sent_ps);
    lemma_close_by((true, t), chain[i], now, q, Some(paths[i]), ev_data(new.hist[h0 + i]));
}

#[verifier::spinoff_prover]
pub proof fn lemma_has_close(d: quic::datagram::SpecOutDatagram, ps: Seq<SpecOutPacket>)
    requires
        ps == d.packets,
        has_close(ps),
    ensures
        !quic::conn::no_close(d),
{
    let (p, x) = choose|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() && #[trigger] ps[p].frames[x] is ConnectionClose;
    assert(d.packets[p].frames[x] is ConnectionClose);
}

/// The last call of the unit, which sends nothing, keeps `why_so`.
#[verifier::spinoff_prover]
pub proof fn lemma_end_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs,
                whole_of(run, units, n)[j] + xs)), run[n + 1].slots[c].q)
        }),
{
    let (old, new) = (run[n], run[n + 1]);
    let k = new.hist.len() - old.hist.len();
    let j = led_of(run, units, n).0.who[c];
    let (l, mm, a, b) = (ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    lemma_shape(old, c, now, new, chain, paths);
    assert(chain[k + 1] == new.slots[c].q);
    lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, k);
    lemma_sent_so_far(old, c, now, new, chain, paths, k);
    assert(xs.take(k) =~= xs);
    let t = both_full(h, cfg, l, mm, a + xs, b + xs);
    if chain[k + 1] != chain[k] {
        if conn_table_stuck(chain[k].h3s.conn) {
            lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, k);
        }
        lemma_step_why(chain[k], now, chain[k + 1], None, Seq::empty(), t, t);
    }
}

/// A datagram of the unit with a close of INTERNAL_ERROR, the connection closed at the unit's end.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int, p: int, x: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= i < run[n + 1].hist.len() - run[n].hist.len(),
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
        ({
            let ps = chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps;
            &&& 0 <= p < ps.len() && 0 <= x < ps[p].frames.len()
            &&& ps[p].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            let k = xs[i]->Sent_ps[p].kind;
            &&& close_known(h, cfg, ls[j], led_of(run, units, n).0.ls[j].acts + xs.take(i), k, false, INTERNAL_ERROR)
            &&& close_known(h, cfg, whole(run, units, ls)[j], whole_of(run, units, n)[j] + xs.take(i), k, false, INTERNAL_ERROR)
        }),
{
    hide(run_ok);
    reveal(both_full);
    let (old, new) = (run[n], run[n + 1]);
    let kn = new.hist.len() - old.hist.len();
    let w = led_of(run, units, n).0;
    let j = w.who[c];
    let (l, mm, a, b) = (ls[j], whole(run, units, ls)[j], w.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    let (a1, b1) = (a + xs.take(i), b + xs.take(i));
    let ps = xs[i]->Sent_ps;
    assert(has_close(ps)) by {
        assert(ps[p].frames[x] is ConnectionClose);
    }
    lemma_dgram_reasoned(h, cfg, run, units, ls, n, c, now, chain, paths, i);
    let t = both_full(h, cfg, l, mm, a1, b1);
    assert(reasoned_by((true, t), chain[i + 1]));
    let q = new.slots[c].q;
    lemma_shape(old, c, now, new, chain, paths);
    assert(chain[kn + 1] == q);
    lemma_closed_keeps((false, false), old, c, now, new, chain, paths, i + 1, kn + 1);
    // the end's connection is behind the datagram
    lemma_unit_grounds(h, cfg, run, units, n);
    let w2 = led_of(run, units, n + 1).0;
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let m2 = w2.ls[j];
    let at = a.len() + i;
    assert(m2.acts == a + xs);
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    assert(m2.acts[at] == xs[i]);
    assert(m2.acts.take(at) =~= a1);
    assert(xs[i] is Sent);
    assert(ground(h, cfg.chains, m2.tp, a1, ps, q));
    lemma_life_here(h, cfg, run, units, ls, n, c);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(m2.tp == l.tp) by {
        assert(crate::master::life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_ground_why(h, cfg.chains, l.tp, a1, ps, q, p, x);
    let (app, code, why) = q.h3s.conn.v_close_spec()->0;
    assert(!app && code == INTERNAL_ERROR) by {
        assert(ps[p].frames[x] == close_frame_spec(app, code, why, ps[p].kind));
    }
    assert(chain[i + 1].h3s.conn.v_close_spec() == q.h3s.conn.v_close_spec());
    let kind = ps[p].kind;
    if t {
        assert(may_close(h, cfg, l, a1, false, INTERNAL_ERROR));
        assert(may_close(h, cfg, mm, b1, false, INTERNAL_ERROR));
    } else {
        assert(reason_by((false, false), chain[i + 1], INTERNAL_ERROR));
        assert(reasoned_by((false, false), chain[i + 1]));
        assert(reason_by((false, false), q, INTERNAL_ERROR));
        lemma_known_judged(h, cfg, ls, j, mm, a, b, xs.take(i), ps, q, kind);
    }
}

/// Where the table was not full, the close is the connection's own, and known by both lists of acts.
#[verifier::spinoff_prover]
pub proof fn lemma_known_judged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, mm: Life, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>,
    ps: Seq<SpecOutPacket>, q: SpecQuicServer, kind: PacketKind)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
        a.len() > 0 && a[0] == ls[j].acts[0],
        b.len() > 0,
        alike(ls[j], mm, a, b),
        ground(h, cfg.chains, ls[j].tp, a + ys, ps, q),
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == INTERNAL_ERROR,
        reason_by((false, false), q, INTERNAL_ERROR),
    ensures
        close_known(h, cfg, ls[j], a + ys, kind, false, INTERNAL_ERROR),
        close_known(h, cfg, mm, b + ys, kind, false, INTERNAL_ERROR),
{
    let (l, a1, b1) = (ls[j], a + ys, b + ys);
    lemma_began(h, cfg, ls, j);
    assert(a1.len() > 0 && a1[0] == a[0]);
    lemma_reason_judged(h, cfg, l, a1, ps, q, INTERNAL_ERROR);
    lemma_known_both(h, cfg, l, mm, a, b, ys, kind);
}

/// What is known by plain acts is known by whole ones: the two differ only in what recovery did.
#[verifier::spinoff_prover]
pub proof fn lemma_known_both(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, kind: PacketKind)
    requires
        a.len() > 0 && b.len() > 0,
        alike(l, mm, a, b),
        acts_so(h, cfg, l, a + ys, INTERNAL_ERROR),
    ensures
        close_known(h, cfg, l, a + ys, kind, false, INTERNAL_ERROR),
        close_known(h, cfg, mm, b + ys, kind, false, INTERNAL_ERROR),
{
    let (a1, b1) = (a + ys, b + ys);
    // blind to what recovery did
    crate::woven::lemma_strip_cat(a, ys);
    crate::woven::lemma_strip_cat(b, ys);
    assert(alike(l, mm, a1, b1)) by {
        assert(a1[0] == a[0]);
        assert(b1[0] == b[0]);
    }
    reveal(acts_so);
    if broken(h, cfg, l, a1, false, INTERNAL_ERROR) {
        lemma_broken(h, cfg, l, mm, a1, b1, false, INTERNAL_ERROR);
    } else {
        lemma_may(h, cfg, l, mm, a1, b1, false, INTERNAL_ERROR);
    }
}

/// A full table stays one over the same acts with more, or fewer, of loss recovery's: both lists begin the life's.
#[verifier::spinoff_prover]
pub proof fn lemma_full_moved(h: Seq<Ev>, cfg: SpecConfig, m: Life, wa: Seq<Act>, y: Seq<Act>)
    requires
        full_table(h, cfg, m, wa),
        wa.is_prefix_of(m.acts) && y.is_prefix_of(m.acts),
        strip(wa) == strip(y),
        starts(wa) && starts(y),
    ensures
        full_table(h, cfg, m, y),
{
    let n = choose|n: int| #[trigger] full_at(h, cfg, m, wa, n);
    let x = choose|x: Addr| #[trigger] echoes_due(h, wa.take(n), x) > 0;
    if wa.len() <= y.len() {
        let rest = y.skip(wa.len() as int);
        assert(y =~= wa + rest);
        crate::woven::lemma_strip_cat(wa, rest);
        assert(strip(rest) =~= Seq::<Act>::empty());
        assert forall|i: int| wa.len() <= i < y.len() implies !((#[trigger] y[i]) is Sent) by {
            assert(y[i] == rest[i - wa.len()]);
            if y[i] is Sent {
                lemma_strip_has(rest, i - wa.len());
            }
        }
        assert(y.take(n) =~= wa.take(n));
        assert forall|i: int| n <= i < y.len() implies ((#[trigger] y[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
            if i < wa.len() {
                assert(y[i] == wa[i]);
            }
        }
        assert(full_at(h, cfg, m, y, n));
    } else if n <= y.len() {
        assert(y.take(n) =~= wa.take(n));
        assert forall|i: int| n <= i < y.len() implies ((#[trigger] y[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
            assert(y[i] == wa[i]);
        }
        assert(full_at(h, cfg, m, y, n));
    } else {
        let a = wa.take(n);
        assert(a =~= y + a.skip(y.len() as int));
        crate::woven::lemma_strip_cat(y, a.skip(y.len() as int));
        assert(wa =~= a + wa.skip(n));
        crate::woven::lemma_strip_cat(a, wa.skip(n));
        assert(strip(a) =~= strip(y)) by {
            assert(strip(y) =~= strip(a) + strip(wa.skip(n)));
            assert(strip(a) =~= strip(y) + strip(a.skip(y.len() as int)));
        }
        assert(a[0] == wa[0] || a.len() == 0);
        assert(alike(m, m, a, y) && alike(m, m, y, a));
        assert(forall|kd: PacketKind, pn: u64| #[trigger] is_acked(y, kd, pn) ==> is_acked(a, kd, pn)) by {
            assert forall|kd: PacketKind, pn: u64| #[trigger] is_acked(y, kd, pn) implies is_acked(a, kd, pn) by {
                let i = choose|i: int| 0 <= i < y.len() && ((#[trigger] y[i]) matches Act::Acked { k: k2, pn: q, .. } && k2 == kd && q == pn);
                assert(a[i] == y[i]);
            }
        }
        assert(forall|kd: PacketKind, pn: u64| #[trigger] is_lost(y, kd, pn) ==> is_lost(a, kd, pn)) by {
            assert forall|kd: PacketKind, pn: u64| #[trigger] is_lost(y, kd, pn) implies is_lost(a, kd, pn) by {
                let i = choose|i: int| 0 <= i < y.len() && ((#[trigger] y[i]) matches Act::Lost { k: k2, pn: q, .. } && k2 == kd && q == pn);
                assert(a[i] == y[i]);
            }
        }
        crate::tabled::lemma_tracked_more(h, cfg, m, m, a, y);
        lemma_folds(h, cfg, m, m, a, y);
        assert(echoes_due(h, y, x) == echoes_due(h, a, x));
        assert(y.take(y.len() as int) =~= y);
        assert(full_at(h, cfg, m, y, y.len() as int));
    }
}

/// An act that recovery does not write is in the plain ones.
proof fn lemma_strip_has(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        !is_rec(a[i]),
    ensures
        strip(a).len() > 0,
    decreases a.len(),
{
    if i < a.len() - 1 {
        assert(a.drop_last()[i] == a[i]);
        lemma_strip_has(a.drop_last(), i);
    }
}

} // verus!

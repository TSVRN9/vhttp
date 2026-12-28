//! Row echo-held-records. A close with INTERNAL_ERROR has a reason that its connection's record gives, as before, or it is the glue's for a
//! full table: then the acts before it have `MAX_RECORDS` packets outstanding and owe an echo (`full_table`). One induction over the units of
//! a run: a connection closing with INTERNAL_ERROR alone has both lists of acts of its life full, the plain and the whole.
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

verus! {

/// Both lists of acts of a life have a full table: the plain `la`, of the life `l`, and the whole `wa`, of `m`.
#[verifier::opaque]
pub open spec fn both_full(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>) -> bool {
    full_table(h, cfg, l, la) && full_table(h, cfg, m, wa)
}

/// If act `i` of `a` is a datagram with a CONNECTION_CLOSE of INTERNAL_ERROR, that close is known after the acts before it.
pub open spec fn internal_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    a[i] matches Act::Sent { ps, .. } ==> forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() ==> (#[trigger] ps[p].frames[x]
        matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
        h, cfg, l, a.take(i), ps[p].kind, false, INTERNAL_ERROR))
}

/// Of the lives of the view with world `w` and whole acts `fs`; `ls` and `ms` are the lives at the end, plain and whole.
#[verifier::opaque]
pub open spec fn closes_tabled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, w: World, fs: Seq<Seq<Act>>) -> bool {
    &&& forall|j: int, i: int| 0 <= j < w.ls.len() && 0 <= i < w.ls[j].acts.len() ==> #[trigger] internal_known(h, cfg, ls[j], w.ls[j].acts, i)
    &&& forall|j: int, i: int| 0 <= j < fs.len() && 0 <= i < fs[j].len() ==> #[trigger] internal_known(h, cfg, ms[j], fs[j], i)
}

/// A connection closing with INTERNAL_ERROR alone has both lists full.
#[verifier::opaque]
pub open spec fn slots_tabled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> why_so(
        false,
        (true, both_full(h, cfg, ls[w.who[c]], ms[w.who[c]], w.ls[w.who[c]].acts, fs[w.who[c]])),
        s.slots[c].q,
    )
}

// =====================================================================================================================
// Acts
// =====================================================================================================================

proof fn lemma_filter_more<T>(s: Seq<T>, p: spec_fn(T) -> bool, q: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() && p(#[trigger] s[i]) ==> q(s[i]),
    ensures
        s.filter(p).len() <= s.filter(q).len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() && p(#[trigger] t[i]) implies q(t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_more(t, p, q);
        assert(p(s[s.len() - 1]) ==> q(s[s.len() - 1]));
    }
}

/// Acts that differ only in recovery's have no fewer packets outstanding where nothing more is acknowledged or lost.
proof fn lemma_tracked_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) ==> is_acked(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) ==> is_lost(a, k, pn),
    ensures
        tracked(h, cfg, l, a) <= tracked(h, cfg, m, b),
{
    crate::strip::lemma_blind(h, a);
    crate::strip::lemma_blind(h, b);
    let p = |x: Pkt| x.counts && outstanding(h, cfg, l, a, x);
    let q = |x: Pkt| x.counts && outstanding(h, cfg, m, b, x);
    let s = pkts(h, a);
    assert forall|i: int| 0 <= i < s.len() && p(#[trigger] s[i]) implies q(s[i]) by {
        let x = s[i];
        if discarded(h, cfg, m, b, x.k) {
            assert(alike(m, l, b, a));
            lemma_discarded(h, cfg, m, l, b, a, x.k);
        }
    }
    lemma_filter_more(s, p, q);
    assert(tracked(h, cfg, l, a) == s.filter(p).len()) by {
        assert(p =~= (|x: Pkt| x.counts && outstanding(h, cfg, l, a, x)));
    }
    assert(tracked(h, cfg, m, b) == s.filter(q).len()) by {
        assert(q =~= (|x: Pkt| x.counts && outstanding(h, cfg, m, b, x)));
        assert(pkts(h, b) == s);
    }
}

/// Datagrams sent have acknowledged and lost nothing.
proof fn lemma_sends_decide(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a + xs, k, pn) ==> is_acked(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(a + xs, k, pn) ==> is_lost(a, k, pn),
{
    let b = a + xs;
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) implies is_acked(a, k, pn) by {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
        if i >= a.len() {
            assert(b[i] == xs[i - a.len()]);
        }
        assert(b[i] == a[i]);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) implies is_lost(a, k, pn) by {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
        if i >= a.len() {
            assert(b[i] == xs[i - a.len()]);
        }
        assert(b[i] == a[i]);
    }
}

/// A full table stays one while only closes are sent after it, or nothing.
proof fn lemma_full_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        full_table(h, cfg, l, a),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)),
    ensures
        full_table(h, cfg, l, b),
{
    let n = choose|n: int| #[trigger] full_at(h, cfg, l, a, n);
    assert(b.take(n) =~= a.take(n));
    assert forall|i: int| n <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
    assert(full_at(h, cfg, l, b, n));
}

proof fn lemma_sents_strip(a: Seq<Act>)
    ensures
        sents(strip(a)) == sents(a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_sents_strip(b);
        assert(a =~= b + seq![a.last()]);
        lemma_sents_more(b, seq![a.last()]);
        if is_rec(a.last()) {
            assert(sents(seq![a.last()]) =~= Seq::<Seq<SpecOutPacket>>::empty()) by {
                reveal_with_fuel(sents, 2);
            }
            assert(sents(b) + Seq::<Seq<SpecOutPacket>>::empty() =~= sents(b));
        } else {
            let x = crate::strip::blank(a.last());
            assert(strip(a) =~= strip(b) + seq![x]);
            lemma_sents_more(strip(b), seq![x]);
            assert(sents(seq![x]) =~= sents(seq![a.last()])) by {
                reveal_with_fuel(sents, 2);
            }
        }
    }
}

/// A datagram among the acts that `b` adds to `a` is one of those that its datagrams add.
proof fn lemma_sent_new(a: Seq<Act>, b: Seq<Act>, i: int) -> (s: int)
    requires
        a.is_prefix_of(b),
        a.len() <= i < b.len(),
        b[i] is Sent,
    ensures
        sents(a).len() <= s < sents(b).len(),
        sents(b)[s] == b[i]->Sent_ps,
    decreases b.len(),
{
    let c = b.drop_last();
    assert(b =~= c + seq![b.last()]);
    lemma_sents_more(c, seq![b.last()]);
    assert(c =~= a + c.skip(a.len() as int));
    lemma_sents_more(a, c.skip(a.len() as int));
    if i == b.len() - 1 {
        assert(sents(seq![b.last()]) =~= seq![b.last()->Sent_ps]) by {
            reveal_with_fuel(sents, 2);
        }
        sents(c).len() as int
    } else {
        assert(c[i] == b[i]);
        let s = lemma_sent_new(a, c, i);
        assert((sents(c) + sents(seq![b.last()]))[s] == sents(c)[s]);
        s
    }
}

proof fn lemma_put_sends(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        put_all(a, xs) == a + xs,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_put_sends(a, xs.drop_last());
        assert(xs.last() == xs[xs.len() - 1]);
        assert((a + xs.drop_last()).push(xs.last()) =~= a + xs);
    } else {
        assert(a + xs =~= a);
    }
}

// =====================================================================================================================
// A transmit unit
// =====================================================================================================================

/// What the unit `n` of a run, a transmit on `c`, is made of.
pub open spec fn transmit_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& one_clock(h)
    &&& run_ok(h, cfg, run, units)
    &&& lives_are(run, units, ls)
    &&& lives_told(h, cfg, ls)
    &&& 0 <= n < units.len()
    &&& units[n] == (Unit::Transmit { slot: c, now })
    &&& sends_chain(run[n], c, now, run[n + 1], chain, paths)
    &&& chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0
    &&& paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1
}

/// Where the glue finds the table stuck, both lists of acts so far are full.
#[verifier::spinoff_prover]
proof fn lemma_stuck_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        transmit_of(h, cfg, run, units, ls, n, c, now, chain, paths),
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
    ensures
        ({
            let (j, xs) = (led_of(run, units, n).0.who[c], chain_acts(run[n], c, now, run[n + 1]).take(m));
            both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs, whole_of(run, units, n)[j] + xs)
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    reveal(both_full);
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    let k = new.hist.len() - old.hist.len();
    let v = chain[m].h3s.conn;
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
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
    // whole and plain agree but for recovery's
    crate::woven::lemma_wholes_upto(h, cfg, run, units, n, n);
    crate::plain::lemma_plain_upto(h, cfg, run, units, n);
    assert(strip(b0) == strip(a0) && starts(b0) && starts(a0) && a0.len() > 0 && b0.len() > 0) by {
        lemma_began(h, cfg, ls, j);
        lemma_life_here(h, cfg, run, units, ls, n, c);
    }
    crate::woven::lemma_strip_add(a0, ys);
    crate::woven::lemma_strip_add(b0, ys);
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        assert(a[0] == a0[0]);
        assert(b[0] == b0[0]);
    }
    assert(alike(l, mm, b, b) && alike(l, l, b, a) && alike(l, mm, a, b));
    lemma_tracked_more(h, cfg, l, mm, b, b);
    assert(crate::woven::plain_acts(a0));
    assert(forall|kd: PacketKind, pn: u64| !is_acked(a0, kd, pn) && !is_lost(a0, kd, pn)) by {
        reveal(crate::woven::plain_acts);
    }
    lemma_sends_decide(a0, ys);
    lemma_tracked_more(h, cfg, l, l, b, a);
    lemma_folds(h, cfg, l, mm, a, b);
    assert(echoes_due(h, b, x) == echoes_due(h, a, x));
    assert(tracked(h, cfg, l, b) >= MAX_RECORDS);
    assert(a.take(a.len() as int) =~= a && b.take(b.len() as int) =~= b);
    assert(full_at(h, cfg, l, a, a.len() as int));
    assert(full_at(h, cfg, mm, b, b.len() as int));
}

/// The life that slot `c` leads at view `n` has begun, and the whole life goes on from its acts at the view.
proof fn lemma_life_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n <= units.len(),
        led_of(run, units, n).0.who.contains_key(c),
    ensures
        ({
            let (w, j) = (led_of(run, units, n).0, led_of(run, units, n).0.who[c]);
            let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
            &&& 0 <= j < w.ls.len() <= ls.len()
            &&& a.len() > 0 && a.is_prefix_of(ls[j].acts) && a[0] == ls[j].acts[0]
            &&& w.ls[j].tp == ls[j].tp
            &&& strip(b) == strip(a) && starts(b) && starts(a) && b.len() > 0
            &&& b.is_prefix_of(whole(run, units, ls)[j].acts)
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (w, j) = (led_of(run, units, n).0, led_of(run, units, n).0.who[c]);
    let end = units.len() as int;
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    crate::wrote::lemma_wrote_upto(h, cfg, run, units, n);
    crate::wrote::lemma_wrote_from(h, cfg, run, units, n, end);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, end);
    if n < end {
        crate::wrote::lemma_led_step(h, cfg, run, units, n);
    } else {
        crate::wrote::lemma_led_step(h, cfg, run, units, n - 1);
    }
    assert(led_of(run, units, end).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(crate::master::life_grows(w.ls[j], ls[j]));
    assert(ticks_ok(run[n].hist, w.ls[j]));
    let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    assert(a[0] == ls[j].acts.take(a.len() as int)[0]);
    assert(strip(b) == strip(a) && starts(b)) by {
        reveal(wholes);
    }
    assert(starts(a));
    assert(b.len() > 0) by {
        reveal_with_fuel(strip, 1);
        crate::woven::lemma_strip_add(a, Seq::empty());
        assert(a.len() > 0 && !is_rec(a[0]));
    }
    assert(b.is_prefix_of(whole_of(run, units, end)[j])) by {
        reveal(acts_grow);
        reveal(wholes);
    }
}

/// The first `m` datagrams that the unit sends, by the state after them.
proof fn lemma_sent_so_far(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, unit_gens(old, c, now, new)) == chain_acts(old, c, now, new).take(m),
        forall|i: int| 0 <= i < chain_acts(old, c, now, new).len() ==> (#[trigger] chain_acts(old, c, now, new)[i]) is Sent,
        chain_acts(old, c, now, new).len() == new.hist.len() - old.hist.len(),
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let gs = unit_gens(old, c, now, new);
    let ys = sent_acts(n, old.slots[c].q, chain[m], m, gs);
    let xs = chain_acts(old, c, now, new);
    let l0 = old.slots[c].q.h3s.conn.v_out_log().len() as int;
    assert forall|i: int| 0 <= i < m implies #[trigger] ys[i] == xs[i] by {
        lemma_chain_dgram(old, c, now, new, chain, paths, i);
        crate::sealed::lemma_chain_kept(new.hist, n, old.slots[c], now, paths, chain, k, i + 1, m);
        crate::outs::lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, i + 1);
        assert(chain[i + 1].h3s.conn.v_out_log().len() == l0 + i + 1);
        assert(chain[m].h3s.conn.v_out_log()[l0 + i] == chain[i + 1].h3s.conn.v_out_log()[l0 + i]);
    }
    assert(ys =~= xs.take(m));
}

/// The datagrams of the unit: from a state `chain[i]`, closed or stuck, only closes; and it stays closed.
proof fn lemma_only_closes_at(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m < new.hist.len() - old.hist.len(),
        !(chain[m].h3s.conn.v_phase_spec() is Open) || conn_table_stuck(chain[m].h3s.conn),
    ensures
        !(chain[m + 1].h3s.conn.v_phase_spec() is Open),
        only_closes(chain_acts(old, c, now, new)[m]->Sent_ps),
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let out = ev_data(new.hist[n + m]);
    assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m));
    lemma_chain_dgram(old, c, now, new, chain, paths, m);
    crate::outs::lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, m + 1);
    crate::shut::lemma_shut_sends(chain[m], now, chain[m + 1], Some(paths[m]), out);
}

/// Closed, a connection keeps its close and its reason to the end of the unit.
#[verifier::spinoff_prover]
proof fn lemma_closed_keeps(w: (bool, bool), old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
    m: int, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        !(chain[m].h3s.conn.v_phase_spec() is Open),
        0 <= m <= i <= new.hist.len() - old.hist.len() + 1,
    ensures
        !(chain[i].h3s.conn.v_phase_spec() is Open),
        chain[i].h3s.conn.v_close_spec() == chain[m].h3s.conn.v_close_spec(),
        reasoned_by(w, chain[m]) ==> reasoned_by(w, chain[i]),
    decreases i,
{
    if m < i {
        let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
        lemma_closed_keeps(w, old, c, now, new, chain, paths, m, i - 1);
        let p = chain[i - 1];
        if i <= k || chain[k + 1] != chain[k] {
            let (r, out) = if i <= k {
                assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, i - 1));
                (Some(paths[i - 1]), ev_data(new.hist[n + i - 1]))
            } else {
                (None, Seq::<u8>::empty())
            };
            let _ = crate::shut::lemma_one_sent(p, now, chain[i], r, out);
            if reasoned_by(w, chain[m]) {
                assert(why_so(true, w, p)) by {
                    reveal(why_so);
                }
                lemma_transmit_known(true, w, p, now, chain[i], r, out);
                reveal(why_so);
            }
        }
    }
}

/// The states of the unit: `why_so` holds at each, with the table full, or not, by the acts so far.
#[verifier::spinoff_prover]
proof fn lemma_chain_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        transmit_of(h, cfg, run, units, ls, n, c, now, chain, paths),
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
    hide(full_table);
    hide(crate::recovered::chain_of);
    hide(whole_of);
    hide(led_of);
    hide(chain_acts);
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    reveal(both_full);
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let (l, mm, a, b) = (ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a && b + xs.take(0) =~= b);
    } else {
        let y = m - 1;
        lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, y);
        let t = both_full(h, cfg, l, mm, a + xs.take(y), b + xs.take(y));
        let t2 = both_full(h, cfg, l, mm, a + xs.take(m), b + xs.take(m));
        let h0 = old.hist.len() as int;
        let out = ev_data(new.hist[h0 + y]);
        assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, y));
        lemma_sent_so_far(old, c, now, new, chain, paths, m);
        lemma_chain_dgram(old, c, now, new, chain, paths, y);
        let (p, q) = (chain[y], chain[m]);
        let stuck = conn_table_stuck(p.h3s.conn);
        if stuck {
            lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, y);
        }
        if p.h3s.conn.v_phase_spec() is Open && !stuck {
            assert(why_so(false, (true, false), p)) by {
                reveal(why_so);
            }
            lemma_transmit_known(false, (true, false), p, now, q, Some(paths[y]), out);
            lemma_why_more(false, (true, false), (true, t2), q);
        } else {
            lemma_only_closes_at(old, c, now, new, chain, paths, y);
            if t {
                let (a1, b1, a2, b2) = (a + xs.take(y), b + xs.take(y), a + xs.take(m), b + xs.take(m));
                assert(a1.is_prefix_of(a2) && b1.is_prefix_of(b2)) by {
                    assert(a1 =~= a2.take(a1.len() as int));
                    assert(b1 =~= b2.take(b1.len() as int));
                }
                assert forall|i: int| a1.len() <= i < a2.len() implies ((#[trigger] a2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
                    assert(a2[i] == xs[y]);
                }
                assert forall|i: int| b1.len() <= i < b2.len() implies ((#[trigger] b2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
                    assert(b2[i] == xs[y]);
                }
                lemma_full_grows(h, cfg, l, a1, a2);
                lemma_full_grows(h, cfg, mm, b1, b2);
            }
            lemma_transmit_known(false, (true, t), p, now, q, Some(paths[y]), out);
            lemma_why_more(false, (true, t), (true, t2), q);
        }
    }
}

/// A datagram with a close is sent by a connection with a reason, by the table full before it.
#[verifier::spinoff_prover]
proof fn lemma_dgram_reasoned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        transmit_of(h, cfg, run, units, ls, n, c, now, chain, paths),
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
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    hide(whole_of);
    hide(led_of);
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let xs = chain_acts(old, c, now, new);
    let t = both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(i), whole_of(run, units, n)[j] + xs.take(i));
    lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, i);
    if conn_table_stuck(chain[i].h3s.conn) {
        lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, i);
    }
    let h0 = old.hist.len() as int;
    assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, i));
    lemma_chain_dgram(old, c, now, new, chain, paths, i);
    let q = chain[i + 1];
    lemma_has_close(q.h3s.conn.v_out_log().last(), xs[i]->Sent_ps);
    lemma_close_by((true, t), chain[i], now, q, Some(paths[i]), ev_data(new.hist[h0 + i]));
}

proof fn lemma_has_close(d: quic::datagram::SpecOutDatagram, ps: Seq<SpecOutPacket>)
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
proof fn lemma_end_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        transmit_of(h, cfg, run, units, ls, n, c, now, chain, paths),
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
    hide(crate::recovered::chain_of);
    hide(whole_of);
    hide(led_of);
    hide(chain_acts);
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, new) = (run[n], run[n + 1]);
    let k = new.hist.len() - old.hist.len();
    let j = led_of(run, units, n).0.who[c];
    let (l, mm, a, b) = (ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    assert(chain.len() == k + 2 && chain.last() == new.slots[c].q && (k > 0 && chain[k + 1] == chain[k] || transmit_step(
        chain[k], now, chain[k + 1], None, Seq::empty())));
    assert(chain[k + 1] == new.slots[c].q);
    lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, k);
    lemma_sent_so_far(old, c, now, new, chain, paths, k);
    assert(xs.take(k) =~= xs);
    let t = both_full(h, cfg, l, mm, a + xs, b + xs);
    assert(why_so(false, (true, t), chain[k]));
    if chain[k + 1] != chain[k] {
        if conn_table_stuck(chain[k].h3s.conn) {
            lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, k);
        }
        lemma_transmit_known(false, (true, t), chain[k], now, chain[k + 1], None, Seq::empty());
    }
    assert(why_so(false, (true, t), chain[k + 1]));
}

/// A datagram of the unit with a close of INTERNAL_ERROR, the connection closed at the unit's end.
#[verifier::spinoff_prover]
proof fn lemma_dgram_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int, p: int, x: int)
    requires
        transmit_of(h, cfg, run, units, ls, n, c, now, chain, paths),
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
    hide(full_table);
    hide(crate::recovered::chain_of);
    hide(whole_of);
    hide(led_of);
    hide(chain_acts);
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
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
        lemma_began(h, cfg, ls, j);
        assert(a1.len() > 0 && a1[0] == a[0]);
        lemma_reason_judged(h, cfg, l, a1, ps, q, INTERNAL_ERROR);
        // blind to what recovery did
        crate::woven::lemma_strip_add(a, xs.take(i));
        crate::woven::lemma_strip_add(b, xs.take(i));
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
}

/// What a transmit unit adds to the acts of the lives.
proof fn lemma_unit_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
            &&& sent_ok(run[n], c, now, run[n + 1])
            &&& w.who.contains_key(c) && w2.who == w.who
            &&& w2.ls.len() == w.ls.len() && 0 <= w.who[c] < w.ls.len()
            &&& forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w2.ls[j]).acts == if j == w.who[c] {
                w.ls[j].acts + chain_acts(run[n], c, now, run[n + 1])
            } else {
                w.ls[j].acts
            }
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(sent_ok(old, c, now, new)) by {
        reveal(unit_ok);
    }
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
}

// =====================================================================================================================
// Every unit
// =====================================================================================================================

/// One unit keeps `closes_tabled` and `slots_tabled`.
#[verifier::spinoff_prover]
proof fn lemma_transmit_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, n).0, whole_of(run, units, n)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n], led_of(run, units, n).0, whole_of(run, units, n)),
    ensures
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, n + 1).0, whole_of(run, units, n + 1)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n + 1], led_of(run, units, n + 1).0, whole_of(run, units, n + 1)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let xs = chain_acts(old, c, now, new);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    assert(sends_chain(old, c, now, new, chain, paths));
    assert(transmit_of(h, cfg, run, units, ls, n, c, now, chain, paths));
    let kn = new.hist.len() - old.hist.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    let t = both_full(h, cfg, ls[j], ms[j], w.ls[j].acts, fs[j]);
    assert(why_so(false, (true, t), old.slots[c].q)) by {
        reveal(slots_tabled);
    }
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, n + 1);
    assert(fs.len() == w.ls.len() && fs2.len() == w2.ls.len()) by {
        reveal(wholes);
    }
    let q = new.slots[c].q;
    let closed = !(q.h3s.conn.v_phase_spec() is Open);
    if closed {
        lemma_ended_acts(h, cfg, run, units, n, c, now);
    }
    // the states
    lemma_end_tabled(h, cfg, run, units, ls, n, c, now, chain, paths);
    assert(chain[kn + 1] == q);
    assert(slots_tabled(h, cfg, ls, ms, new, w2, fs2)) by {
        assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies why_so(false, (true, both_full(h, cfg, ls[w2.who[d]], ms[w2.who[d]],
            w2.ls[w2.who[d]].acts, fs2[w2.who[d]])), new.slots[d].q) by {
            if d == c {
                if closed {
                    assert(w2.ls[j].acts == w.ls[j].acts + xs);
                    assert(fs2[j] == fs[j] + xs);
                } else {
                    reveal(why_so);
                }
            } else {
                lemma_other_slot(h, cfg, run, units, ls, n, d);
            }
        }
        reveal(slots_tabled);
    }
    // the datagrams
    assert forall|i2: int, i: int| 0 <= i2 < w2.ls.len() && 0 <= i < w2.ls[i2].acts.len() implies #[trigger] internal_known(h, cfg, ls[i2], w2.ls[i2].acts, i) by {
        let a = w.ls[i2].acts;
        if i < a.len() {
            assert(w2.ls[i2].acts[i] == a[i] && w2.ls[i2].acts.take(i) =~= a.take(i));
            assert(internal_known(h, cfg, ls[i2], a, i)) by {
                reveal(closes_tabled);
            }
        } else {
            assert(i2 == j);
            let m = i - a.len();
            assert(w2.ls[i2].acts[i] == xs[m] && w2.ls[i2].acts.take(i) =~= a + xs.take(m));
            let ps = xs[m]->Sent_ps;
            assert forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() implies (#[trigger] ps[p].frames[x]
                matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
                h, cfg, ls[j], w2.ls[i2].acts.take(i), ps[p].kind, false, INTERNAL_ERROR)) by {
                if ps[p].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR {
                    lemma_dgram_known(h, cfg, run, units, ls, n, c, now, chain, paths, m, p, x);
                }
            }
        }
    }
    assert forall|i2: int, i: int| 0 <= i2 < fs2.len() && 0 <= i < fs2[i2].len() implies #[trigger] internal_known(h, cfg, ms[i2], fs2[i2], i) by {
        let b = fs[i2];
        assert(b.is_prefix_of(fs2[i2])) by {
            reveal(acts_grow);
        }
        if i < b.len() {
            assert(fs2[i2][i] == b[i] && fs2[i2].take(i) =~= b.take(i));
            assert(internal_known(h, cfg, ms[i2], b, i)) by {
                reveal(closes_tabled);
            }
        } else if i2 == j && closed {
            let m = i - b.len();
            assert(fs2[i2] == b + xs);
            assert(fs2[i2][i] == xs[m] && fs2[i2].take(i) =~= b + xs.take(m));
            let ps = xs[m]->Sent_ps;
            assert forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() implies (#[trigger] ps[p].frames[x]
                matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
                h, cfg, ms[j], fs2[i2].take(i), ps[p].kind, false, INTERNAL_ERROR)) by {
                if ps[p].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR {
                    lemma_dgram_known(h, cfg, run, units, ls, n, c, now, chain, paths, m, p, x);
                }
            }
        } else if fs2[i2][i] is Sent {
            // a datagram here is one of the unit's, sent by a connection still open: no close
            let s = lemma_sent_new(b, fs2[i2], i);
            assert(strip(b) == strip(w.ls[i2].acts) && strip(fs2[i2]) == strip(w2.ls[i2].acts)) by {
                reveal(wholes);
            }
            lemma_sents_strip(b);
            lemma_sents_strip(w.ls[i2].acts);
            lemma_sents_strip(fs2[i2]);
            lemma_sents_strip(w2.ls[i2].acts);
            if i2 != j {
                assert(false);
            }
            lemma_sents_more(w.ls[j].acts, xs);
            let m = s - sents(w.ls[j].acts).len();
            lemma_sents_each(xs, m);
            assert forall|y: int| 0 <= y < kn implies !has_close((#[trigger] xs[y])->Sent_ps) by {
                if has_close(xs[y]->Sent_ps) {
                    lemma_dgram_reasoned(h, cfg, run, units, ls, n, c, now, chain, paths, y);
                    lemma_closed_keeps((false, false), old, c, now, new, chain, paths, y + 1, kn + 1);
                }
            }
            assert(!has_close(xs[m]->Sent_ps));
        }
    }
    reveal(closes_tabled);
}

/// Of datagrams sent, the `m`th of `sents` is the `m`th act's.
proof fn lemma_sents_each(xs: Seq<Act>, m: int)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= m < sents(xs).len(),
    ensures
        m < xs.len(),
        sents(xs)[m] == xs[m]->Sent_ps,
    decreases xs.len(),
{
    if xs.len() == 0 {
        reveal_with_fuel(sents, 1);
    } else {
        let y = xs.drop_last();
        assert(xs =~= y + seq![xs.last()]);
        lemma_sents_more(y, seq![xs.last()]);
        assert(sents(seq![xs.last()]) =~= seq![xs.last()->Sent_ps]) by {
            assert(xs.last() == xs[xs.len() - 1]);
            reveal_with_fuel(sents, 2);
        }
        lemma_sents_count(y);
        if m < y.len() {
            lemma_sents_each(y, m);
            assert(y[m] == xs[m]);
        }
    }
}

proof fn lemma_sents_count(xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        sents(xs).len() == xs.len(),
    decreases xs.len(),
{
    if xs.len() == 0 {
        reveal_with_fuel(sents, 1);
    } else {
        let y = xs.drop_last();
        assert(xs =~= y + seq![xs.last()]);
        lemma_sents_count(y);
        lemma_sents_more(y, seq![xs.last()]);
        assert(sents(seq![xs.last()]) =~= seq![xs.last()->Sent_ps]) by {
            assert(xs.last() == xs[xs.len() - 1]);
            reveal_with_fuel(sents, 2);
        }
    }
}

/// A unit that ends a connection adds its datagrams to its whole life, and nothing of recovery's.
proof fn lemma_ended_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            whole_of(run, units, n + 1)[j] == whole_of(run, units, n)[j] + chain_acts(run[n], c, now, run[n + 1])
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let fs = whole_of(run, units, n);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let xs = chain_acts(old, c, now, new);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    let b = fs[j];
    assert(w2.ls[j].acts.skip(w.ls[j].acts.len() as int) =~= xs);
    crate::challenged::lemma_leader(new, w2, c);
    lemma_put_sends(b, xs);
    assert(whole_of(run, units, n + 1) == whole_next(old, u, new, w, w2, fs));
    reveal(whole_next);
}

/// A slot that the transmit did not send for.
#[verifier::spinoff_prover]
proof fn lemma_other_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, d: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        led_of(run, units, n + 1).0.who.contains_key(d),
        !(units[n] matches Unit::Transmit { slot, .. } && slot == d),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n], led_of(run, units, n).0, whole_of(run, units, n)),
    ensures
        ({
            let j = led_of(run, units, n + 1).0.who[d];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n + 1).0.ls[j].acts,
                whole_of(run, units, n + 1)[j])), run[n + 1].slots[d].q)
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    reveal(both_full);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(new.slots.contains_key(d)) by {
        assert(w2.who.dom().contains(d));
        assert(new.slots.dom().contains(d));
    }
    let j = w2.who[d];
    if old.slots.contains_key(d) {
        lemma_who_stays(h, cfg, run, units, n, d);
        let (p, q) = (old.slots[d].q, new.slots[d].q);
        let t = both_full(h, cfg, ls[j], ms[j], w.ls[j].acts, fs[j]);
        let t2 = both_full(h, cfg, ls[j], ms[j], w2.ls[j].acts, fs2[j]);
        assert(why_so(false, (true, t), p)) by {
            assert(w.who.contains_key(d));
            reveal(slots_tabled);
        }
        let given = lemma_slot_called(old, u, new, d);
        if p != q {
            let k: nat = match given {
                Some(x) => pkts_from(x, 0),
                None => 0,
            };
            lemma_spend_step((true, t), p, q, k);
        }
        if t {
            lemma_wholes_upto(h, cfg, run, units, n, n);
            lemma_wholes_upto(h, cfg, run, units, n, n + 1);
            let (a, a2, b, b2) = (w.ls[j].acts, w2.ls[j].acts, fs[j], fs2[j]);
            assert(a.is_prefix_of(a2)) by {
                assert(crate::master::life_grows(w.ls[j], w2.ls[j])) by {
                    reveal_with_fuel(wholes, 1);
                }
            }
            assert(b.is_prefix_of(b2)) by {
                reveal(acts_grow);
                reveal(wholes);
            }
            lemma_slot_silent(h, cfg, run, units, n, j);
            assert(sents(a2) == sents(a));
            assert(strip(b) == strip(a) && strip(b2) == strip(a2)) by {
                reveal(wholes);
            }
            lemma_sents_strip(a);
            lemma_sents_strip(a2);
            lemma_sents_strip(b);
            lemma_sents_strip(b2);
            assert forall|i: int| a.len() <= i < a2.len() implies ((#[trigger] a2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
                crate::credit::lemma_none_sent(a, a2, i);
            }
            assert forall|i: int| b.len() <= i < b2.len() implies ((#[trigger] b2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
                crate::credit::lemma_none_sent(b, b2, i);
            }
            lemma_full_grows(h, cfg, ls[j], a, a2);
            lemma_full_grows(h, cfg, ms[j], b, b2);
        }
        lemma_why_more(false, (true, t), (true, t2), q);
    } else {
        let (bd, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, d);
        lemma_accept_known(bd, 0, now, r, tp, new.slots[d].q, ev);
        lemma_why_more(false, (false, false), (true, both_full(h, cfg, ls[j], ms[j], w2.ls[j].acts, fs2[j])), new.slots[d].q);
    }
}

/// A connection that stayed leads the life it led.
proof fn lemma_who_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, d: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        run[n].slots.contains_key(d) && run[n + 1].slots.contains_key(d),
    ensures
        ({
            let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
            &&& w.who.contains_key(d) && w2.who[d] == w.who[d]
            &&& 0 <= w.who[d] < w.ls.len() <= w2.ls.len()
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let w = led_of(run, units, n).0;
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    crate::pathed::lemma_who_on(old, u, new, w, d);
    crate::h3_told::lemma_moved(old, u, new, w);
}

/// A unit that does not send for the life `j` adds no datagram to it.
proof fn lemma_slot_silent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        0 <= j < led_of(run, units, n).0.ls.len(),
        units[n] matches Unit::Transmit { slot, .. } ==> j != led_of(run, units, n).0.who[slot],
    ensures
        sents(led_of(run, units, n + 1).0.ls[j].acts) == sents(led_of(run, units, n).0.ls[j].acts),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    if let Unit::Transmit { slot, now } = u {
        lemma_unit_acts(h, cfg, run, units, n, slot, now);
    } else {
        crate::numbers::lemma_unit_silent(old, u, new, w);
        assert(led_of(run, units, n + 1) == led_next(old, u, new, place_of(run, units, n), led_of(run, units, n)));
    }
}

/// A unit that is no transmit keeps `closes_tabled` and `slots_tabled`.
#[verifier::spinoff_prover]
proof fn lemma_quiet_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        !(units[n] is Transmit),
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, n).0, whole_of(run, units, n)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n], led_of(run, units, n).0, whole_of(run, units, n)),
    ensures
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, n + 1).0, whole_of(run, units, n + 1)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n + 1], led_of(run, units, n + 1).0, whole_of(run, units, n + 1)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, n + 1);
    assert(fs.len() == w.ls.len() && fs2.len() == w2.ls.len()) by {
        reveal(wholes);
    }
    crate::numbers::lemma_unit_silent(old, u, new, w);
    assert(led_of(run, units, n + 1) == led_next(old, u, new, place_of(run, units, n), led_of(run, units, n)));
    assert(slots_tabled(h, cfg, ls, ms, new, w2, fs2)) by {
        assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies why_so(false, (true, both_full(h, cfg, ls[w2.who[d]], ms[w2.who[d]],
            w2.ls[w2.who[d]].acts, fs2[w2.who[d]])), new.slots[d].q) by {
            lemma_other_slot(h, cfg, run, units, ls, n, d);
        }
        reveal(slots_tabled);
    }
    assert forall|i2: int, i: int| 0 <= i2 < w2.ls.len() && 0 <= i < w2.ls[i2].acts.len() implies #[trigger] internal_known(h, cfg, ls[i2], w2.ls[i2].acts, i) by {
        let a2 = w2.ls[i2].acts;
        let a = if i2 < w.ls.len() { w.ls[i2].acts } else { Seq::<Act>::empty() };
        if i2 < w.ls.len() {
            assert(crate::master::life_grows(w.ls[i2], w2.ls[i2]));
        }
        if i < a.len() {
            assert(a2[i] == a[i] && a2.take(i) =~= a.take(i));
            assert(internal_known(h, cfg, ls[i2], a, i)) by {
                reveal(closes_tabled);
            }
        } else {
            assert(sents(a) =~= sents(a2) || i2 >= w.ls.len() && sents(a2) =~= Seq::<Seq<SpecOutPacket>>::empty()) by {
                reveal_with_fuel(sents, 1);
            }
            assert(sents(a) == sents(a2)) by {
                reveal_with_fuel(sents, 1);
            }
            crate::credit::lemma_none_sent(a, a2, i);
        }
    }
    assert forall|i2: int, i: int| 0 <= i2 < fs2.len() && 0 <= i < fs2[i2].len() implies #[trigger] internal_known(h, cfg, ms[i2], fs2[i2], i) by {
        let a2 = w2.ls[i2].acts;
        let a = if i2 < w.ls.len() { w.ls[i2].acts } else { Seq::<Act>::empty() };
        let b = if i2 < w.ls.len() { fs[i2] } else { Seq::<Act>::empty() };
        assert(b.is_prefix_of(fs2[i2])) by {
            reveal(acts_grow);
        }
        if i < b.len() {
            assert(fs2[i2][i] == b[i] && fs2[i2].take(i) =~= b.take(i));
            assert(internal_known(h, cfg, ms[i2], b, i)) by {
                reveal(closes_tabled);
            }
        } else {
            assert(strip(b) == strip(a) && strip(fs2[i2]) == strip(a2)) by {
                reveal(wholes);
                reveal_with_fuel(strip, 1);
            }
            lemma_sents_strip(a);
            lemma_sents_strip(a2);
            lemma_sents_strip(b);
            lemma_sents_strip(fs2[i2]);
            assert(sents(a) == sents(a2)) by {
                reveal_with_fuel(sents, 1);
            }
            crate::credit::lemma_none_sent(b, fs2[i2], i);
        }
    }
    reveal(closes_tabled);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_tabled_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= k <= units.len(),
    ensures
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, k).0, whole_of(run, units, k)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    if k == 0 {
        reveal(closes_tabled);
        reveal(slots_tabled);
    } else {
        let n = k - 1;
        lemma_tabled_upto(h, cfg, run, units, ls, n);
        if let Unit::Transmit { slot, now } = units[n] {
            lemma_transmit_tabled(h, cfg, run, units, ls, n, slot, now);
        } else {
            lemma_quiet_tabled(h, cfg, run, units, ls, n);
        }
    }
}

/// Of the lives of a run, plain and whole: each close of INTERNAL_ERROR is known.
pub proof fn lemma_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        forall|i: int| 0 <= i < ls[j].acts.len() ==> #[trigger] internal_known(h, cfg, ls[j], ls[j].acts, i),
        forall|i: int| 0 <= i < whole(run, units, ls)[j].acts.len() ==> #[trigger] internal_known(
            h, cfg, whole(run, units, ls)[j], whole(run, units, ls)[j].acts, i),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(one_clock);
    hide(lives_told);
    let n = units.len() as int;
    lemma_tabled_upto(h, cfg, run, units, ls, n);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(whole_of(run, units, n).len() == ls.len()) by {
        reveal(wholes);
    }
    reveal(closes_tabled);
}

} // verus!

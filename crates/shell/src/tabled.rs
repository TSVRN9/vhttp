//! A close with INTERNAL_ERROR has a reason that its connection's record gives, as before, or it is the glue's for a
//! full table: then the acts before it have `MAX_RECORDS` packets outstanding and owe an echo (`full_table`). One induction over the units of
//! a run: a connection closing with INTERNAL_ERROR alone has both lists of acts of its life full, the plain and the whole.
use crate::tabled_chain::{echo_at, echo_table};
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
use crate::tabled_end::{lemma_based0, lemma_ending_shape};
use crate::tabled_chain::{based, slot_why, unsent, done_full, both_echo, both_full, lemma_dgram_reasoned, lemma_end_tabled, lemma_dgram_known};

verus! {

/// If act `i` of `a` is a datagram with a CONNECTION_CLOSE of INTERNAL_ERROR, that close is known after the acts before it.
pub open spec fn internal_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    a[i] matches Act::Sent { ps, .. } ==> forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() ==> (#[trigger] ps[p].frames[x]
        matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
        h, cfg, l, a.take(i), ps[p].kind, false, INTERNAL_ERROR))
}

/// Act `t` of `m` is act `i` of the plain list `a`, the two lists before them one but for loss recovery's acts, and `m`'s acts until then had
/// the HANDSHAKE_DONE dropped under a full table.
pub open spec fn done_posn(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, i: int, t: int) -> bool {
    &&& 0 <= t < m.acts.len()
    &&& m.acts[t] == a[i]
    &&& strip(m.acts.take(t)) == strip(a.take(i))
    &&& done_full(h, cfg, m, m.acts.take(t))
}

/// What `internal_known` says, of the plain list `a` of `l`, with that one ground taken from the whole life `m`: the plain list says of no loss.
#[verifier::opaque]
pub open spec fn internal_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, i: int) -> bool {
    a[i] matches Act::Sent { ps, .. } ==> forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() ==> (#[trigger] ps[p].frames[x]
        matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
        h, cfg, l, a.take(i), ps[p].kind, false, INTERNAL_ERROR) || exists|t: int| #[trigger] done_posn(h, cfg, m, a, i, t))
}

/// Of the lives of the view with world `w` and whole acts `fs`; `ls` and `ms` are the lives at the end, plain and whole.
#[verifier::opaque]
pub open spec fn plain_known(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, w: World) -> bool {
    forall|j: int, i: int| 0 <= j < w.ls.len() && 0 <= i < w.ls[j].acts.len() ==> #[trigger] internal_beside(h, cfg, ls[j], ms[j], w.ls[j].acts, i)
}

#[verifier::opaque]
pub open spec fn whole_known(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>, fs: Seq<Seq<Act>>) -> bool {
    forall|j: int, i: int| 0 <= j < fs.len() && 0 <= i < fs[j].len() ==> #[trigger] internal_known(h, cfg, ms[j], fs[j], i)
}

pub open spec fn closes_tabled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, w: World, fs: Seq<Seq<Act>>) -> bool {
    &&& plain_known(h, cfg, ls, ms, w)
    &&& whole_known(h, cfg, ms, fs)
}

/// A connection closing with INTERNAL_ERROR alone has a full table by its lists (`slot_why`).
#[verifier::opaque]
pub open spec fn slots_tabled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_why(h, cfg, ls[w.who[c]], ms[w.who[c]], w.ls[w.who[c]].acts, fs[w.who[c]],
        s.slots[c].q)
}

// =====================================================================================================================
// Acts
// =====================================================================================================================

pub proof fn lemma_filter_more<T>(s: Seq<T>, p: spec_fn(T) -> bool, q: spec_fn(T) -> bool)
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
pub proof fn lemma_tracked_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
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
    assert(pkts(h, b) == s);
    reveal(tracked);
}

/// Datagrams sent have acknowledged and lost nothing.
pub proof fn lemma_sends_decide(a: Seq<Act>, xs: Seq<Act>)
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
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn);
        if i >= a.len() {
            assert(b[i] == xs[i - a.len()]);
        }
        assert(b[i] == a[i]);
    }
}

/// A full table stays one while only closes are sent after it, or nothing.
pub proof fn lemma_full_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        echo_table(h, cfg, l, a),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)),
    ensures
        echo_table(h, cfg, l, b),
{
    let n = choose|n: int| #[trigger] echo_at(h, cfg, l, a, n);
    assert(b.take(n) =~= a.take(n));
    assert forall|i: int| n <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
    assert(echo_at(h, cfg, l, b, n));
}

pub proof fn lemma_sents_strip(a: Seq<Act>)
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
pub proof fn lemma_sent_new(a: Seq<Act>, b: Seq<Act>, i: int) -> (s: int)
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

pub proof fn lemma_put_sends(a: Seq<Act>, xs: Seq<Act>)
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

/// The life that slot `c` leads at view `n` has begun, and the whole life goes on from its acts at the view.
pub proof fn lemma_no_life(run: Seq<SpecServer>, units: Seq<Unit>)
    ensures
        led_of(run, units, 0).0.who.dom() =~= Set::<ConnId>::empty(),
{
    reveal(led_of);
}

#[verifier::spinoff_prover]
pub proof fn lemma_life_plain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= n <= units.len(),
        led_of(run, units, n).0.who.contains_key(c),
    ensures
        ({
            let (w, j) = (led_of(run, units, n).0, led_of(run, units, n).0.who[c]);
            let a = w.ls[j].acts;
            &&& 0 <= j < w.ls.len() <= ls.len()
            &&& a.len() > 0 && a.is_prefix_of(ls[j].acts) && a[0] == ls[j].acts[0]
            &&& w.ls[j].tp == ls[j].tp
        }),
{
    let (w, j) = (led_of(run, units, n).0, led_of(run, units, n).0.who[c]);
    let end = units.len() as int;
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    if end == 0 {
        lemma_no_life(run, units);
    }
    crate::wrote::lemma_wrote_upto(h, cfg, run, units, n);
    crate::wrote::lemma_wrote_from(h, cfg, run, units, n, end);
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
    assert(w.ls[j].acts[0] == ls[j].acts.take(w.ls[j].acts.len() as int)[0]);
}

/// A life's acts begin with one that recovery does not write: the plain ones are not empty.
pub proof fn lemma_strip_some(a: Seq<Act>)
    requires
        a.len() > 0,
        !is_rec(a[0]),
    ensures
        strip(a).len() > 0,
    decreases a.len(),
{
    if a.len() > 1 && is_rec(a.last()) {
        assert(a.drop_last()[0] == a[0]);
        lemma_strip_some(a.drop_last());
    }
}

/// The whole acts of a life beside its plain ones.
#[verifier::spinoff_prover]
pub proof fn lemma_life_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= n <= units.len(),
        0 <= j < led_of(run, units, n).0.ls.len() <= ls.len(),
        starts(led_of(run, units, n).0.ls[j].acts),
        led_of(run, units, n).0.ls[j].acts.len() > 0,
    ensures
        ({
            let (a, b) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j]);
            &&& strip(b) == strip(a) && starts(b) && b.len() > 0
            &&& b.is_prefix_of(whole(run, units, ls)[j].acts)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, n).0;
    let end = units.len() as int;
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, end);
    assert(led_of(run, units, end).0.ls == ls) by {
        reveal(lives_are);
    }
    let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    assert(strip(b) == strip(a) && starts(b)) by {
        reveal(wholes);
    }
    lemma_strip_some(a);
    assert(b.len() > 0);
    assert(b.is_prefix_of(whole_of(run, units, end)[j])) by {
        reveal(acts_grow);
        reveal(wholes);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_life_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId)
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
    let (w, j) = (led_of(run, units, n).0, led_of(run, units, n).0.who[c]);
    lemma_life_plain(h, cfg, run, units, ls, n, c);
    assert(starts(w.ls[j].acts)) by {
        lemma_began(h, cfg, ls, j);
        assert(w.ls[j].acts[0] == ls[j].acts[0]);
    }
    lemma_life_whole(h, cfg, run, units, ls, n, j);
}

/// The first `m` datagrams that the unit sends, by the state after them.
pub proof fn lemma_sent_so_far(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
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
pub proof fn lemma_only_closes_at(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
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
pub proof fn lemma_closed_keeps(w: (bool, bool), old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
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

/// What a transmit unit adds to the acts of the lives.
pub proof fn lemma_unit_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64)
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

/// `lemma_transmit_tabled`: the connections' states.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_tabled_slots(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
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
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n + 1], led_of(run, units, n + 1).0, whole_of(run, units, n + 1)),
{
    hide(run_ok);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let xs = chain_acts(old, c, now, new);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    assert(sends_chain(old, c, now, new, chain, paths));
    let kn = new.hist.len() - old.hist.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    assert(slot_why(h, cfg, ls[j], ms[j], w.ls[j].acts, fs[j], old.slots[c].q)) by {
        reveal(slots_tabled);
    }
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, n + 1);
    assert(fs.len() == w.ls.len() && fs2.len() == w2.ls.len()) by {
        reveal(wholes);
    }
    let q = new.slots[c].q;
    let closed = !(q.h3s.conn.v_phase_spec() is Open);
    let (g, lo) = if closed {
        lemma_ending_shape(h, cfg, run, units, ls, n, c, now, chain, paths)
    } else {
        lemma_based0(h, cfg, run, units, ls, n, c, now, chain, paths);
        assert(chain[0] == old.slots[c].q && xs.take(0) =~= Seq::<Act>::empty() && w.ls[j].acts + xs.take(0) =~= w.ls[j].acts) by {
            crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
        }
        (fs[j], 0)
    };
    // the states
    lemma_end_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo);
    assert(chain[kn + 1] == q);
    assert(slots_tabled(h, cfg, ls, ms, new, w2, fs2)) by {
        assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies slot_why(h, cfg, ls[w2.who[d]], ms[w2.who[d]],
            w2.ls[w2.who[d]].acts, fs2[w2.who[d]], new.slots[d].q) by {
            if d == c {
                if closed {
                    assert(w2.ls[j].acts == w.ls[j].acts + xs);
                    assert(fs2[j] == g + xs.subrange(lo, xs.len() as int));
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
}

/// `lemma_transmit_tabled`: the plain lists of acts.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_tabled_plain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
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
        plain_known(h, cfg, ls, whole(run, units, ls), led_of(run, units, n + 1).0),
{
    hide(run_ok);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let xs = chain_acts(old, c, now, new);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    assert(sends_chain(old, c, now, new, chain, paths));
    let kn = new.hist.len() - old.hist.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    assert(slot_why(h, cfg, ls[j], ms[j], w.ls[j].acts, fs[j], old.slots[c].q)) by {
        reveal(slots_tabled);
    }
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, n + 1);
    assert(fs.len() == w.ls.len() && fs2.len() == w2.ls.len()) by {
        reveal(wholes);
    }
    let q = new.slots[c].q;
    let closed = !(q.h3s.conn.v_phase_spec() is Open);
    assert forall|i2: int, i: int| 0 <= i2 < w2.ls.len() && 0 <= i < w2.ls[i2].acts.len() implies #[trigger] internal_beside(h, cfg, ls[i2], ms[i2],
        w2.ls[i2].acts, i) by {
        let a = w.ls[i2].acts;
        if i < a.len() {
            assert(w2.ls[i2].acts[i] == a[i] && w2.ls[i2].acts.take(i) =~= a.take(i));
            assert(internal_beside(h, cfg, ls[i2], ms[i2], a, i)) by {
                reveal(plain_known);
            }
            lemma_beside_same(h, cfg, ls[i2], ms[i2], a, w2.ls[i2].acts, i);
        } else {
            assert(i2 == j);
            let m = i - a.len();
            assert(w2.ls[i2].acts[i] == xs[m] && w2.ls[i2].acts.take(i) =~= a + xs.take(m));
            if closed {
                lemma_plain_closing(h, cfg, run, units, ls, n, c, now, chain, paths, w2.ls[i2].acts, i);
            } else {
                lemma_open_no_close(h, cfg, run, units, ls, n, c, now, chain, paths, m);
                lemma_beside_quiet(h, cfg, ls[i2], ms[i2], w2.ls[i2].acts, i);
            }
        }
    }
    reveal(plain_known);
}

/// A datagram with no close, or an act that is none, asks no reason of either list.
pub proof fn lemma_beside_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, i: int)
    requires
        a[i] is Sent ==> !has_close(a[i]->Sent_ps),
    ensures
        internal_beside(h, cfg, l, m, a, i),
{
    reveal(internal_beside);
}

/// The same act after the same acts.
pub proof fn lemma_beside_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, i: int)
    requires
        internal_beside(h, cfg, l, m, a, i),
        a[i] == b[i],
        a.take(i) == b.take(i),
    ensures
        internal_beside(h, cfg, l, m, b, i),
{
    reveal(internal_beside);
    assert forall|t: int| #[trigger] done_posn(h, cfg, m, a, i, t) implies done_posn(h, cfg, m, b, i, t) by {}
}

/// A datagram of the unit that ends a connection, in the plain list of acts: the reason is in the plain list, or in the whole one where the
/// datagram stands in it.
#[verifier::spinoff_prover]
pub proof fn lemma_plain_closing(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a2: Seq<Act>, i: int)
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
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
        }),
        ({
            let j = led_of(run, units, n).0.who[c];
            let a = led_of(run, units, n).0.ls[j].acts;
            &&& a2 == a + chain_acts(run[n], c, now, run[n + 1])
            &&& a.len() <= i < a2.len()
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            internal_beside(h, cfg, ls[j], whole(run, units, ls)[j], a2, i)
        }),
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = led_of(run, units, n).0.who[c];
    let (a, mm) = (led_of(run, units, n).0.ls[j].acts, whole(run, units, ls)[j]);
    let xs = chain_acts(old, c, now, new);
    let m = i - a.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    let (g, lo) = lemma_ending_shape(h, cfg, run, units, ls, n, c, now, chain, paths);
    assert(a2[i] == xs[m] && a2.take(i) =~= a + xs.take(m));
    let ps = xs[m]->Sent_ps;
    if m >= lo {
        let t = g.len() + m - lo;
        lemma_plain_place(h, cfg, run, units, ls, n, c, now, chain, g, lo, m);
        let wa = g + xs.subrange(lo, m);
        assert forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() implies (#[trigger] ps[p].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
            h, cfg, ls[j], a2.take(i), ps[p].kind, false, INTERNAL_ERROR) || done_full(h, cfg, mm, wa)) by {
            if ps[p].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR {
                lemma_dgram_known(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m, p, x);
            }
        }
        if a2[i] is Sent {
            lemma_beside_placed(h, cfg, ls[j], mm, a2, i, t, wa);
        } else {
            lemma_beside_quiet(h, cfg, ls[j], mm, a2, i);
        }
    } else {
        assert(!has_close(ps));
        lemma_beside_quiet(h, cfg, ls[j], mm, a2, i);
    }
}

/// The whole list a transmit leaves begins the whole life's.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_next_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            whole_of(run, units, n + 1)[j].is_prefix_of(whole(run, units, ls)[j].acts)
        }),
{
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = led_of(run, units, n).0.who[c];
    lemma_life_here(h, cfg, run, units, ls, n + 1, c);
    assert(whole_of(run, units, n + 1)[j].is_prefix_of(whole(run, units, ls)[j].acts));
}

/// Where a datagram after those `g` follows stands in the whole list of a unit that ends its connection.
#[verifier::spinoff_prover]
pub proof fn lemma_plain_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, g: Seq<Act>, lo: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        based(run, units, ls, n, c, now, chain, g, lo),
        lo <= m < chain_acts(run[n], c, now, run[n + 1]).len(),
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            whole_of(run, units, n + 1)[j] == g + xs.subrange(lo, xs.len() as int)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let (a, mm) = (led_of(run, units, n).0.ls[j].acts, whole(run, units, ls)[j]);
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            let (t, wa) = (g.len() + m - lo, g + xs.subrange(lo, m));
            &&& 0 <= t < mm.acts.len()
            &&& mm.acts[t] == xs[m]
            &&& mm.acts.take(t) == wa
            &&& strip(wa) == strip(a + xs.take(m))
        }),
{
    let j = led_of(run, units, n).0.who[c];
    let xs = chain_acts(run[n], c, now, run[n + 1]);
    lemma_whole_next_prefix(h, cfg, run, units, ls, n, c, now);
    lemma_place(whole(run, units, ls)[j].acts, whole_of(run, units, n + 1)[j], g, xs, lo, m);
    lemma_join_alike(run, units, ls, n, c, now, chain, g, lo, m);
}

/// Of a list `f` that goes on from `g` with what of `xs` comes from `lo` on, and begins `full`: act `m` of `xs` and what stands before it.
pub proof fn lemma_place(full: Seq<Act>, f: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, lo: int, m: int)
    requires
        0 <= lo <= m < xs.len(),
        f == g + xs.subrange(lo, xs.len() as int),
        f.is_prefix_of(full),
    ensures
        ({
            let t = g.len() + m - lo;
            &&& 0 <= t < full.len()
            &&& full[t] == xs[m]
            &&& full.take(t) == g + xs.subrange(lo, m)
        }),
{
    let t = g.len() + m - lo;
    assert(f.len() == g.len() + (xs.len() - lo));
    assert(f =~= full.take(f.len() as int));
    assert(f[t] == xs.subrange(lo, xs.len() as int)[m - lo]);
    assert(full[t] == full.take(f.len() as int)[t]);
    assert(full.take(t) =~= f.take(t));
    assert(f.take(t) =~= g + xs.subrange(lo, m));
}

/// A datagram placed in the whole list gives the plain one its reason: each close of INTERNAL_ERROR in it is known by the plain acts before
/// it, or the whole ones before its place had the HANDSHAKE_DONE dropped.
pub proof fn lemma_beside_placed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, i: int, t: int, wa: Seq<Act>)
    requires
        a[i] is Sent,
        0 <= t < m.acts.len(),
        m.acts[t] == a[i],
        m.acts.take(t) == wa,
        strip(wa) == strip(a.take(i)),
        ({
            let ps = a[i]->Sent_ps;
            forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() ==> (#[trigger] ps[p].frames[x]
                matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
                h, cfg, l, a.take(i), ps[p].kind, false, INTERNAL_ERROR) || done_full(h, cfg, m, wa))
        }),
    ensures
        internal_beside(h, cfg, l, m, a, i),
{
    reveal(internal_beside);
    if done_full(h, cfg, m, wa) {
        assert(done_posn(h, cfg, m, a, i, t));
    }
}

/// The plain list and the whole one, at a datagram after those `g` follows, are one but for loss recovery's acts.
pub proof fn lemma_join_alike(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>,
    g: Seq<Act>, lo: int, m: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        lo <= m <= chain_acts(run[n], c, now, run[n + 1]).len(),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            strip(g + xs.subrange(lo, m)) == strip(led_of(run, units, n).0.ls[j].acts + xs.take(m))
        }),
{
    let j = led_of(run, units, n).0.who[c];
    let (a, xs) = (led_of(run, units, n).0.ls[j].acts, chain_acts(run[n], c, now, run[n + 1]));
    crate::tabled_chain::lemma_based_alike(run, units, ls, n, c, now, chain, g, lo);
    crate::tabled_chain::lemma_of_join(a, xs, lo, m);
    crate::woven::lemma_strip_cat(g, xs.subrange(lo, m));
    crate::woven::lemma_strip_cat(a + xs.take(lo), xs.subrange(lo, m));
}

/// `lemma_transmit_tabled`: the whole lists of acts.
#[verifier::spinoff_prover]
/// A datagram of the unit that ends a connection, in the whole list of acts.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_closing(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, a: Seq<Act>, i: int)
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
        g.len() <= i < a.len(),
        0 <= lo <= chain_acts(run[n], c, now, run[n + 1]).len(),
        a == g + chain_acts(run[n], c, now, run[n + 1]).subrange(lo, chain_acts(run[n], c, now, run[n + 1]).len() as int),
        based(run, units, ls, n, c, now, chain, g, lo),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts
                + chain_acts(run[n], c, now, run[n + 1]).take(lo), g, chain[lo])
        }),
        crate::tabled_chain::last_open(run, n, c, chain, lo),
    ensures
        internal_known(h, cfg, whole(run, units, ls)[led_of(run, units, n).0.who[c]], a, i),
{
    hide(run_ok);
    let j = led_of(run, units, n).0.who[c];
    let xs = chain_acts(run[n], c, now, run[n + 1]);
    let m = i - g.len() + lo;
    lemma_sent_so_far(run[n], c, now, run[n + 1], chain, paths, 0);
    assert(lo <= m < xs.len());
    let ms = whole(run, units, ls);
    assert(a[i] == xs[m] && a.take(i) =~= g + xs.subrange(lo, m));
    if xs[m] is Sent {
        let ps = xs[m]->Sent_ps;
        assert forall|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() implies (#[trigger] ps[p].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code == INTERNAL_ERROR ==> close_known(
            h, cfg, ms[j], a.take(i), ps[p].kind, false, INTERNAL_ERROR)) by {
            if ps[p].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR {
                lemma_dgram_known(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m, p, x);
            }
        }
    }
}

/// A connection still open after the unit sent no close in it.
#[verifier::spinoff_prover]
pub proof fn lemma_open_no_close(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, y: int)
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
        run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= y < run[n + 1].hist.len() - run[n].hist.len(),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
        }),
    ensures
        !has_close(chain_acts(run[n], c, now, run[n + 1])[y]->Sent_ps),
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    let xs = chain_acts(old, c, now, new);
    let kn = new.hist.len() - old.hist.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    if has_close(xs[y]->Sent_ps) {
        let j = led_of(run, units, n).0.who[c];
        lemma_based0(h, cfg, run, units, ls, n, c, now, chain, paths);
        assert(chain[0] == old.slots[c].q && xs.take(0) =~= Seq::<Act>::empty()
            && led_of(run, units, n).0.ls[j].acts + xs.take(0) =~= led_of(run, units, n).0.ls[j].acts) by {
            crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
        }
        lemma_dgram_reasoned(h, cfg, run, units, ls, n, c, now, chain, paths, whole_of(run, units, n)[j], 0, y);
        lemma_closed_keeps((false, false), old, c, now, new, chain, paths, y + 1, kn + 1);
    }
}

/// A datagram with no close, or an act that is none, asks no reason.
pub proof fn lemma_known_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        a[i] is Sent ==> !has_close(a[i]->Sent_ps),
    ensures
        internal_known(h, cfg, l, a, i),
{
}

/// An act the woven list added to the view's asks no reason: a datagram among them has no close.
pub proof fn lemma_known_sent_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, lo: int, i: int)
    requires
        a[i] == g[i],
        b.len() <= i < g.len(),
        0 <= lo <= xs.len(),
        b.is_prefix_of(g),
        sents(g) == sents(b) + sents(xs.take(lo)),
        forall|y: int| 0 <= y < xs.len() ==> (#[trigger] xs[y]) is Sent,
        forall|y: int| 0 <= y < lo ==> !has_close((#[trigger] xs[y])->Sent_ps),
    ensures
        internal_known(h, cfg, l, a, i),
{
    if g[i] is Sent {
        lemma_quiet_woven(b, g, xs, lo, i);
    }
    lemma_known_quiet(h, cfg, l, a, i);
}

/// An act that the unit ending a connection added to its whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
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
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
        }),
        ({
            let j = led_of(run, units, n).0.who[c];
            whole_of(run, units, n)[j].len() <= i < whole_of(run, units, n + 1)[j].len()
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            internal_known(h, cfg, whole(run, units, ls)[j], whole_of(run, units, n + 1)[j], i)
        }),
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let b = whole_of(run, units, n)[j];
    let a = whole_of(run, units, n + 1)[j];
    let xs = chain_acts(old, c, now, new);
    let (g, lo) = lemma_ending_shape(h, cfg, run, units, ls, n, c, now, chain, paths);
    if i >= g.len() {
        lemma_whole_closing(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, a, i);
    } else {
        assert(b.is_prefix_of(g) && a.len() == g.len() + xs.len() - lo) by {
            reveal(crate::tabled_chain::based_at);
        }
        assert(a[i] == g[i]);
        lemma_sent_so_far(old, c, now, new, chain, paths, 0);
        lemma_known_sent_open(h, cfg, whole(run, units, ls)[j], a, b, g, xs, lo, i);
    }
}

/// A datagram among what the woven list added to the view's has no close, where none of the unit's first `lo` does.
pub proof fn lemma_quiet_woven(b: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, lo: int, i: int)
    requires
        b.len() <= i < g.len(),
        0 <= lo <= xs.len(),
        g[i] is Sent,
        b.is_prefix_of(g),
        sents(g) == sents(b) + sents(xs.take(lo)),
        forall|y: int| 0 <= y < xs.len() ==> (#[trigger] xs[y]) is Sent,
        forall|y: int| 0 <= y < lo ==> !has_close((#[trigger] xs[y])->Sent_ps),
    ensures
        !has_close(g[i]->Sent_ps),
{
    let s = lemma_sent_new(b, g, i);
    let zs = xs.take(lo);
    assert forall|y: int| 0 <= y < zs.len() implies (#[trigger] zs[y]) is Sent && !has_close(zs[y]->Sent_ps) by {
        assert(zs[y] == xs[y]);
    }
    let m = s - sents(b).len();
    lemma_sents_each(zs, m);
}

/// One act of `lemma_transmit_tabled_whole`.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_tabled_whole_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, i2: int, i: int)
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
        0 <= i2 < whole_of(run, units, n + 1).len(),
        0 <= i < whole_of(run, units, n + 1)[i2].len(),
    ensures
        internal_known(h, cfg, whole(run, units, ls)[i2], whole_of(run, units, n + 1)[i2], i),
{
    hide(run_ok);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let xs = chain_acts(old, c, now, new);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    assert(sends_chain(old, c, now, new, chain, paths));
    let kn = new.hist.len() - old.hist.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    assert(slot_why(h, cfg, ls[j], ms[j], w.ls[j].acts, fs[j], old.slots[c].q)) by {
        reveal(slots_tabled);
    }
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_wholes_upto(h, cfg, run, units, n, n + 1);
    assert(fs.len() == w.ls.len() && fs2.len() == w2.ls.len()) by {
        reveal(wholes);
    }
    let q = new.slots[c].q;
    let closed = !(q.h3s.conn.v_phase_spec() is Open);
    let b = fs[i2];
    assert(b.is_prefix_of(fs2[i2])) by {
        reveal(acts_grow);
    }
    if i < b.len() {
        assert(fs2[i2][i] == b[i] && fs2[i2].take(i) =~= b.take(i));
        assert(internal_known(h, cfg, ms[i2], b, i)) by {
            reveal(whole_known);
        }
    } else if i2 == j && closed {
        lemma_ended_at(h, cfg, run, units, ls, n, c, now, chain, paths, i);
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
            lemma_open_no_close(h, cfg, run, units, ls, n, c, now, chain, paths, y);
        }
        assert(!has_close(xs[m]->Sent_ps));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_transmit_tabled_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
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
        whole_known(h, cfg, whole(run, units, ls), whole_of(run, units, n + 1)),
{
    hide(run_ok);
    let w2 = led_of(run, units, n + 1).0;
    let fs2 = whole_of(run, units, n + 1);
    let ms = whole(run, units, ls);
    assert forall|i2: int, i: int| 0 <= i2 < fs2.len() && 0 <= i < fs2[i2].len() implies #[trigger] internal_known(h, cfg, ms[i2], fs2[i2], i) by {
        lemma_transmit_tabled_whole_at(h, cfg, run, units, ls, n, c, now, i2, i);
    }
    reveal(whole_known);
}

/// One unit keeps `closes_tabled` and `slots_tabled`.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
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
    hide(run_ok);
    lemma_transmit_tabled_slots(h, cfg, run, units, ls, n, c, now);
    lemma_transmit_tabled_plain(h, cfg, run, units, ls, n, c, now);
    lemma_transmit_tabled_whole(h, cfg, run, units, ls, n, c, now);
}

/// Of datagrams sent, the `m`th of `sents` is the `m`th act's.
pub proof fn lemma_sents_each(xs: Seq<Act>, m: int)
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

pub proof fn lemma_sents_count(xs: Seq<Act>)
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

/// A slot that the transmit did not send for.
#[verifier::spinoff_prover]
pub proof fn lemma_other_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, d: ConnId)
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
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n + 1).0.ls[j].acts,
                whole_of(run, units, n + 1)[j], run[n + 1].slots[d].q)
        }),
{
    hide(run_ok);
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
        let (a, a2, b, b2) = (w.ls[j].acts, w2.ls[j].acts, fs[j], fs2[j]);
        let (full, echo) = (both_full(h, cfg, ls[j], ms[j], a, b), both_echo(h, cfg, ls[j], ms[j], a, b));
        assert(slot_why(h, cfg, ls[j], ms[j], a, b, p)) by {
            assert(w.who.contains_key(d));
            reveal(slots_tabled);
        }
        let given = lemma_slot_called(old, u, new, d);
        lemma_quiet_grows(h, cfg, run, units, ls, n, d);
        let (full2, echo2) = (both_full(h, cfg, ls[j], ms[j], a2, b2), both_echo(h, cfg, ls[j], ms[j], a2, b2));
        if p != q {
            let k: nat = match given {
                Some(x) => pkts_from(x, 0),
                None => 0,
            };
            crate::tabled_chain::lemma_why_called(p, q, k, full, echo, full2, echo2);
        } else {
            lemma_why_more(false, (true, full), (true, full2), q);
            if unsent(q) {
                lemma_why_more(false, (true, echo), (true, echo2), q);
            }
        }
    } else {
        let (bd, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, d);
        lemma_accept_known(bd, 0, now, r, tp, new.slots[d].q, ev);
        lemma_why_more(false, (false, false), (true, both_full(h, cfg, ls[j], ms[j], w2.ls[j].acts, fs2[j])), new.slots[d].q);
        lemma_why_more(false, (false, false), (true, both_echo(h, cfg, ls[j], ms[j], w2.ls[j].acts, fs2[j])), new.slots[d].q);
    }
}

/// A table that the lists of a connection had full at a view they have full at the next, of a unit that sends it nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, d: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        led_of(run, units, n + 1).0.who.contains_key(d),
        !(units[n] matches Unit::Transmit { slot, .. } && slot == d),
        run[n].slots.contains_key(d),
    ensures
        ({
            let j = led_of(run, units, n + 1).0.who[d];
            let ms = whole(run, units, ls);
            let (a, a2) = (led_of(run, units, n).0.ls[j].acts, led_of(run, units, n + 1).0.ls[j].acts);
            let (b, b2) = (whole_of(run, units, n)[j], whole_of(run, units, n + 1)[j]);
            &&& both_full(h, cfg, ls[j], ms[j], a, b) ==> both_full(h, cfg, ls[j], ms[j], a2, b2)
            &&& both_echo(h, cfg, ls[j], ms[j], a, b) ==> both_echo(h, cfg, ls[j], ms[j], a2, b2)
        }),
{
    hide(run_ok);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let (fs, fs2) = (whole_of(run, units, n), whole_of(run, units, n + 1));
    let ms = whole(run, units, ls);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    lemma_who_stays(h, cfg, run, units, n, d);
    let j = w2.who[d];
    let (a, a2, b, b2) = (w.ls[j].acts, w2.ls[j].acts, fs[j], fs2[j]);
    let (full, echo) = (both_full(h, cfg, ls[j], ms[j], a, b), both_echo(h, cfg, ls[j], ms[j], a, b));
    if full || echo {
        lemma_wholes_upto(h, cfg, run, units, n, n);
        lemma_wholes_upto(h, cfg, run, units, n, n + 1);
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
        if echo {
            reveal(both_echo);
            lemma_full_grows(h, cfg, ls[j], a, a2);
            lemma_full_grows(h, cfg, ms[j], b, b2);
            reveal(both_full);
        }
        if full {
            reveal(both_full);
            if done_full(h, cfg, ms[j], b) {
                crate::tabled_chain::lemma_done_on(h, cfg, ms[j], b, b2);
            }
            if both_echo(h, cfg, ls[j], ms[j], a, b) {
                reveal(both_echo);
                lemma_full_grows(h, cfg, ls[j], a, a2);
                lemma_full_grows(h, cfg, ms[j], b, b2);
            }
        }
    }
}

/// A connection that stayed leads the life it led.
pub proof fn lemma_who_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, d: ConnId)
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
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let w = led_of(run, units, n).0;
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    crate::pathed::lemma_who_on(old, u, new, w, d);
    crate::h3_told::lemma_moved(old, u, new, w);
}

/// The same of one step.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_step(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: crate::wrote::Led, j: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        !(u is Transmit),
        0 <= j < led_next(old, u, new, p, r).0.ls.len(),
    ensures
        sents(led_next(old, u, new, p, r).0.ls[j].acts) == if j < r.0.ls.len() {
            sents(r.0.ls[j].acts)
        } else {
            Seq::<Seq<SpecOutPacket>>::empty()
        },
{
    crate::numbers::lemma_unit_silent(old, u, new, r.0);
    reveal(led_next);
}

/// A unit that is no transmit adds no datagram to any life.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_sends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        !(units[n] is Transmit),
        0 <= j < led_of(run, units, n + 1).0.ls.len(),
    ensures
        sents(led_of(run, units, n + 1).0.ls[j].acts) == if j < led_of(run, units, n).0.ls.len() {
            sents(led_of(run, units, n).0.ls[j].acts)
        } else {
            Seq::<Seq<SpecOutPacket>>::empty()
        },
{
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(led_of(run, units, n + 1) == led_next(run[n], units[n], run[n + 1], place_of(run, units, n), led_of(run, units, n))) by {
        reveal(led_of);
    }
    lemma_quiet_step(run[n], units[n], run[n + 1], place_of(run, units, n), led_of(run, units, n), j);
}

/// A unit that does not send for the life `j` adds no datagram to it.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_silent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        0 <= j < led_of(run, units, n).0.ls.len(),
        units[n] matches Unit::Transmit { slot, .. } ==> j != led_of(run, units, n).0.who[slot],
    ensures
        sents(led_of(run, units, n + 1).0.ls[j].acts) == sents(led_of(run, units, n).0.ls[j].acts),
{
    if let Unit::Transmit { slot, now } = units[n] {
        crate::wrote::lemma_led_step(h, cfg, run, units, n);
        lemma_unit_acts(h, cfg, run, units, n, slot, now);
    } else {
        crate::wrote::lemma_led_step(h, cfg, run, units, n);
        lemma_quiet_sends(h, cfg, run, units, n, j);
    }
}

/// `lemma_quiet_tabled`: the connections' states.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_tabled_slots(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int)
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
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n + 1], led_of(run, units, n + 1).0, whole_of(run, units, n + 1)),
{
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
        assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies slot_why(h, cfg, ls[w2.who[d]], ms[w2.who[d]],
            w2.ls[w2.who[d]].acts, fs2[w2.who[d]], new.slots[d].q) by {
            lemma_other_slot(h, cfg, run, units, ls, n, d);
        }
        reveal(slots_tabled);
    }
}

/// `lemma_quiet_tabled`: the plain lists of acts.
#[verifier::spinoff_prover]
/// One act of `lemma_quiet_tabled_plain`.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_tabled_plain_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, i2: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        !(units[n] is Transmit),
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, n).0, whole_of(run, units, n)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n], led_of(run, units, n).0, whole_of(run, units, n)),
        0 <= i2 < led_of(run, units, n + 1).0.ls.len(),
        0 <= i < led_of(run, units, n + 1).0.ls[i2].acts.len(),
    ensures
        internal_beside(h, cfg, ls[i2], whole(run, units, ls)[i2], led_of(run, units, n + 1).0.ls[i2].acts, i),
{
    hide(run_ok);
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
    let a2 = w2.ls[i2].acts;
    let a = if i2 < w.ls.len() { w.ls[i2].acts } else { Seq::<Act>::empty() };
    if i2 < w.ls.len() {
        assert(crate::master::life_grows(w.ls[i2], w2.ls[i2]));
    }
    if i < a.len() {
        assert(a2[i] == a[i] && a2.take(i) =~= a.take(i));
        assert(internal_beside(h, cfg, ls[i2], ms[i2], a, i)) by {
            reveal(plain_known);
        }
        lemma_beside_same(h, cfg, ls[i2], ms[i2], a, a2, i);
    } else {
        lemma_quiet_sends(h, cfg, run, units, n, i2);
        assert(sents(a) == sents(a2)) by {
            reveal_with_fuel(sents, 1);
        }
        crate::credit::lemma_none_sent(a, a2, i);
        lemma_beside_quiet(h, cfg, ls[i2], ms[i2], a2, i);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_quiet_tabled_plain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int)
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
        plain_known(h, cfg, ls, whole(run, units, ls), led_of(run, units, n + 1).0),
{
    hide(run_ok);
    let w2 = led_of(run, units, n + 1).0;
    let fs2 = whole_of(run, units, n + 1);
    let ms = whole(run, units, ls);
    assert forall|i2: int, i: int| 0 <= i2 < w2.ls.len() && 0 <= i < w2.ls[i2].acts.len() implies #[trigger] internal_beside(h, cfg, ls[i2], ms[i2], w2.ls[i2].acts, i) by {
        lemma_quiet_tabled_plain_at(h, cfg, run, units, ls, n, i2, i);
    }
    reveal(plain_known);
}

/// `lemma_quiet_tabled`: the whole lists of acts.
#[verifier::spinoff_prover]
/// One act of `lemma_quiet_tabled_whole`.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_tabled_whole_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, i2: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        !(units[n] is Transmit),
        closes_tabled(h, cfg, ls, whole(run, units, ls), led_of(run, units, n).0, whole_of(run, units, n)),
        slots_tabled(h, cfg, ls, whole(run, units, ls), run[n], led_of(run, units, n).0, whole_of(run, units, n)),
        0 <= i2 < whole_of(run, units, n + 1).len(),
        0 <= i < whole_of(run, units, n + 1)[i2].len(),
    ensures
        internal_known(h, cfg, whole(run, units, ls)[i2], whole_of(run, units, n + 1)[i2], i),
{
    hide(run_ok);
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
    let a2 = w2.ls[i2].acts;
    let a = if i2 < w.ls.len() { w.ls[i2].acts } else { Seq::<Act>::empty() };
    let b = if i2 < w.ls.len() { fs[i2] } else { Seq::<Act>::empty() };
    assert(b.is_prefix_of(fs2[i2])) by {
        reveal(acts_grow);
    }
    if i < b.len() {
        assert(fs2[i2][i] == b[i] && fs2[i2].take(i) =~= b.take(i));
        assert(internal_known(h, cfg, ms[i2], b, i)) by {
            reveal(whole_known);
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
        lemma_quiet_sends(h, cfg, run, units, n, i2);
        assert(sents(a) == sents(a2)) by {
            reveal_with_fuel(sents, 1);
        }
        crate::credit::lemma_none_sent(b, fs2[i2], i);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_quiet_tabled_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int)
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
        whole_known(h, cfg, whole(run, units, ls), whole_of(run, units, n + 1)),
{
    hide(run_ok);
    let w2 = led_of(run, units, n + 1).0;
    let fs2 = whole_of(run, units, n + 1);
    let ms = whole(run, units, ls);
    assert forall|i2: int, i: int| 0 <= i2 < fs2.len() && 0 <= i < fs2[i2].len() implies #[trigger] internal_known(h, cfg, ms[i2], fs2[i2], i) by {
        lemma_quiet_tabled_whole_at(h, cfg, run, units, ls, n, i2, i);
    }
    reveal(whole_known);
}

/// A unit that is no transmit keeps `closes_tabled` and `slots_tabled`.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int)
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
    hide(run_ok);
    lemma_quiet_tabled_slots(h, cfg, run, units, ls, n);
    lemma_quiet_tabled_plain(h, cfg, run, units, ls, n);
    lemma_quiet_tabled_whole(h, cfg, run, units, ls, n);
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
    if k == 0 {
        reveal(plain_known);
        reveal(whole_known);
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
        forall|i: int| 0 <= i < ls[j].acts.len() ==> #[trigger] internal_beside(h, cfg, ls[j], whole(run, units, ls)[j], ls[j].acts, i),
        forall|i: int| 0 <= i < whole(run, units, ls)[j].acts.len() ==> #[trigger] internal_known(
            h, cfg, whole(run, units, ls)[j], whole(run, units, ls)[j].acts, i),
{
    let n = units.len() as int;
    lemma_tabled_upto(h, cfg, run, units, ls, n);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(whole_of(run, units, n).len() == ls.len()) by {
        reveal(wholes);
    }
    reveal(plain_known);
    reveal(whole_known);
}

} // verus!

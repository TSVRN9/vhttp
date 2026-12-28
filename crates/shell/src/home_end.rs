//! What is proved of loss recovery's acts at a view of an open connection (`settling.rs`), of the whole lives at the end of a run: the clause
//! `master::rulings_kept`. A connection that ended did no more of recovery, and sent closes alone (`master::quits`); what it sent before that in
//! the unit that ended it, it sent settled.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_fired::*;
use crate::home_lasting::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::decided::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::plain::*;
use crate::recovered::*;
use crate::recs::*;
use crate::ruling::*;
use crate::sealed::unit_gens;
use crate::settling::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::{lemma_polls_none, lemma_polls_then, polls_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, lemma_grew_refl, lemma_grew_trans, sents, LdRun};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::{last_dgram, lemma_rec_transmit};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;

verus! {

// =====================================================================================================================
// The clause, of acts
// =====================================================================================================================

/// `ruled_right` of every act.
#[verifier::opaque]
pub open spec fn all_right(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> #[trigger] ruled_right(h, cfg, l, a, i)
}

/// An act that a connection does once it has ended.
pub open spec fn quit_act(y: Act) -> bool {
    !is_rec(y) && (y matches Act::Sent { ps, .. } ==> all_close(ps))
}

/// Acts whose every verdict is out, as an open connection's are.
pub proof fn lemma_right_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        all_settled(h, cfg, l, a),
        all_verdicts(h, cfg, l, a),
        all_due(h, cfg, l, a),
        all_lasting(h, cfg, l, a),
    ensures
        all_right(h, cfg, l, a),
{
    reveal(all_due);
    reveal(all_lasting);
    reveal(all_settled);
    reveal(all_verdicts);
    reveal(all_right);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] ruled_right(h, cfg, l, a, i) by {
        match a[i] {
            Act::Acked { k, pn } => {
                assert(verdict_ok(h, cfg, l, a.take(i), k, pn, None));
            },
            Act::Lost { k, pn, est } => {
                assert(verdict_ok(h, cfg, l, a.take(i), k, pn, Some(est)));
            },
            Act::Counted { k, pn, .. } => {
                assert(to_count(h, cfg, l, a.take(i), k, pn));
            },
            _ => {},
        }
    }
}

/// What `put_all` puts where.
pub proof fn lemma_put_all_at(b: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !is_rec(#[trigger] xs[i]),
    ensures
        put_all(b, xs).len() == b.len() + xs.len(),
        put_all(b, xs).take(b.len() as int) == b,
        forall|i: int| 0 <= i < xs.len() ==> blank(#[trigger] put_all(b, xs)[b.len() + i]) == blank(xs[i]),
    decreases xs.len(),
{
    let g = put_all(b, xs);
    if xs.len() == 0 {
        assert(g.take(b.len() as int) =~= b);
    } else {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies !is_rec(#[trigger] ys[i]) by {
            assert(ys[i] == xs[i]);
        }
        lemma_put_all_at(b, ys);
        let f = put_all(b, ys);
        assert(!is_rec(xs[xs.len() - 1]));
        assert(g == f.push(moved(f, xs.last())));
        assert(g.take(b.len() as int) =~= f.take(b.len() as int));
        assert forall|i: int| 0 <= i < xs.len() implies blank(#[trigger] g[b.len() + i]) == blank(xs[i]) by {
            if i < ys.len() {
                assert(g[b.len() + i] == f[b.len() + i]);
                assert(ys[i] == xs[i]);
            }
        }
    }
}

/// Acts of a connection that has ended.
#[verifier::spinoff_prover]
pub proof fn lemma_right_quits(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_right(h, cfg, l, b),
        forall|i: int| 0 <= i < xs.len() ==> quit_act(#[trigger] xs[i]),
    ensures
        all_right(h, cfg, l, put_all(b, xs)),
{
    reveal(all_right);
    let (g, n) = (put_all(b, xs), b.len() as int);
    assert forall|i: int| 0 <= i < xs.len() implies !is_rec(#[trigger] xs[i]) by {
        assert(quit_act(xs[i]));
    }
    lemma_put_all_at(b, xs);
    assert forall|m: int| n <= m < g.len() implies quit_act(#[trigger] g[m]) by {
        assert(blank(g[n + (m - n)]) == blank(xs[m - n]));
        assert(quit_act(xs[m - n]));
    }
    assert(quits(g, n)) by {
        assert forall|m: int| n <= m < g.len() implies match #[trigger] g[m] {
            Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => false,
            Act::Sent { ps, .. } => forall|i: int, f: int| 0 <= i < ps.len() && 0 <= f < ps[i].frames.len() ==> #[trigger] ps[i].frames[f] is ConnectionClose,
            _ => true,
        } by {
            assert(quit_act(g[m]));
        }
    }
    assert forall|i: int| 0 <= i < g.len() implies #[trigger] ruled_right(h, cfg, l, g, i) by {
        if i < n {
            assert(ruled_right(h, cfg, l, b, i));
            assert(g[i] == g.take(n)[i]);
            assert(g.take(i) =~= b.take(i));
            if quits(b, i) {
                assert forall|m: int| i <= m < g.len() implies match #[trigger] g[m] {
                    Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => false,
                    Act::Sent { ps, .. } => forall|e: int, f: int| 0 <= e < ps.len() && 0 <= f < ps[e].frames.len() ==> #[trigger] ps[e].frames[f] is ConnectionClose,
                    _ => true,
                } by {
                    if m < n {
                        assert(g[m] == g.take(n)[m]);
                        assert(g[m] == b[m]);
                    }
                }
                assert(quits(g, i));
            }
        } else {
            assert(quit_act(g[i]));
            assert(quits(g, i));
        }
    }
}

/// Datagrams sent by a connection that had everything done.
#[verifier::spinoff_prover]
pub proof fn lemma_settled_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_settled(h, cfg, l, b),
        all_verdicts(h, cfg, l, b),
        rulings(h, cfg, l, x, b),
        risen(h, b, xs),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= n <= xs.len(),
    ensures
        all_settled(h, cfg, l, b + xs.take(n)),
        all_verdicts(h, cfg, l, b + xs.take(n)),
        rulings(h, cfg, l, x, b + xs.take(n)),
        frames_in(h, b + xs.take(n)) == frames_in(h, b),
    decreases n,
{
    let g = b + xs.take(n);
    if n == 0 {
        assert(g =~= b);
    } else {
        lemma_settled_sent(h, cfg, l, x, b, xs, n - 1);
        let (f, y) = (b + xs.take(n - 1), xs[n - 1]);
        assert(y is Sent);
        assert(g =~= f + seq![y]);
        assert(g.drop_last() =~= f && g.last() == y);
        lemma_said_rulings(h, cfg, l, f, b, xs, n - 1, x);
        lemma_over_settled(h, cfg, l, f);
        assert(frames_in(h, g) =~= frames_in(h, f));
        lemma_settled_push(h, cfg, l, f, y);
        lemma_verdicts_push(h, cfg, l, f, y);
        assert(g =~= f.push(y));
    }
}

/// One more, sent when nothing was left to say.
#[verifier::spinoff_prover]
proof fn lemma_settled_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, y: Act)
    requires
        all_settled(h, cfg, l, f),
        settled(h, cfg, l, f),
    ensures
        all_settled(h, cfg, l, f.push(y)),
{
    hide(settled);
    reveal(all_settled);
    let g = f.push(y);
    assert forall|m: int| 0 <= m < g.len() && ((#[trigger] g[m]) is Tick || g[m] is Opened || g[m] is Sent) implies settled(h, cfg, l, g.take(m)) by {
        assert(g.take(m) =~= f.take(m));
        assert(f.take(f.len() as int) =~= f);
        if m < f.len() {
            assert(g[m] == f[m]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_verdicts_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, y: Act)
    requires
        all_verdicts(h, cfg, l, f),
        y is Sent,
    ensures
        all_verdicts(h, cfg, l, f.push(y)),
{
    hide(verdict_ok);
    reveal(all_verdicts);
    let g = f.push(y);
    assert forall|m: int| 0 <= m < g.len() implies match #[trigger] g[m] {
        Act::Acked { k, pn } => verdict_ok(h, cfg, l, g.take(m), k, pn, None),
        Act::Lost { k, pn, est } => verdict_ok(h, cfg, l, g.take(m), k, pn, Some(est)),
        Act::Counted { k, pn, .. } => to_count(h, cfg, l, g.take(m), k, pn),
        _ => true,
    } by {
        if m < f.len() {
            assert(g[m] == f[m]);
            assert(g.take(m) =~= f.take(m));
        }
    }
}

pub proof fn lemma_put_all_sent(b: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        put_all(b, xs) == b + xs,
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(b + xs =~= b);
    } else {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]) is Sent by {
            assert(ys[i] == xs[i]);
        }
        lemma_put_all_sent(b, ys);
        assert(xs[xs.len() - 1] is Sent);
        assert(b + xs =~= (b + ys).push(xs.last()));
    }
}

// =====================================================================================================================
// The transmit that ended a connection
// =====================================================================================================================

/// The history after `i` transmits: the connection's, gone on from where it was, unless all they sent is closes.
#[verifier::spinoff_prover]
proof fn lemma_chain_on(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, x: Rec, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain[i].h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.v_phase_spec() is Open && rec_at(chain[i].h3s.conn, now)
            && chain[i].h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld) && polls_on(chain[i].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        ({
            let y = chain_rec(chain, old.slots[c].addrs, m, x, i);
            y == x || old.slots[c].q.h3s.conn.v_phase_spec() is Open && m < y.n <= m + i && y.addrs == old.slots[c].addrs && y.r.grew(old.slots[c].q.h3s.conn.ld)
                && polls_on(y.r, old.slots[c].q.h3s.conn.ld.steps.len() as int) && y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m)
        }),
    decreases i,
{
    let q0 = old.slots[c].q;
    if i == 0 {
        lemma_grew_refl(q0.h3s.conn.ld);
        lemma_polls_none(q0.h3s.conn.ld, q0.h3s.conn.ld.steps.len() as int);
    } else {
        lemma_chain_on(old, c, now, new, chain, paths, m, x, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
        let (p, q) = (chain[i - 1], chain[i]);
        let e = new.hist[old.hist.len() + i - 1];
        lemma_rec_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
        if q.h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(q)) {
            lemma_grew_trans(q0.h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld);
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
            quictls::qsg::polls::lemma_anew_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
            lemma_polls_then(q0.h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld, p.h3s.conn.v_peer_mad_spec(), false);
        }
    }
}

/// A transmit that left the connection open went by polls alone.
#[verifier::spinoff_prover]
pub proof fn lemma_open_polls(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        polls_on(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let x = arbitrary::<Rec>();
    lemma_chain_on(old, c, now, new, chain, paths, 0, x, k);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_rec_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    if !(k > 0 && chain[k + 1] == chain[k]) {
        quictls::qsg::polls::lemma_polls_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        quictls::qsg::polls::lemma_anew_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_polls_then(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld, chain[k].h3s.conn.v_peer_mad_spec(), true);
    }
}

/// What `chain_rec` finds after the connection's first state does not depend on where it began.
pub proof fn lemma_chain_rec_same(chain: Seq<SpecQuicServer>, addrs: Map<PathId, Addr>, m: int, x: Rec, m2: int, x2: Rec, i: int)
    ensures
        ({
            let (y, z) = (chain_rec(chain, addrs, m, x, i), chain_rec(chain, addrs, m2, x2, i));
            y == x && z == x2 || y.r == z.r && y.n - m == z.n - m2 > 0
        }),
    decreases i,
{
    if i > 0 {
        lemma_chain_rec_same(chain, addrs, m, x, m2, x2, i - 1);
    }
}

/// The acts of a transmit unit on the life of slot `c`, and the history then: what was sent up to the history's end left the connection open,
/// what was sent after it is closes.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& closes_from(a, y.n)
            &&& y.n <= m || e.v_phase_spec() is Open && y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
                && polls_on(y.r, e.ld.steps.len() as int)
            // ... and `y.r` is where one of the transmit's datagrams left it
            &&& y.n <= m || ({
                let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
                y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            })
            // ... and so did the whole unit
            &&& end_ld(run[i], units[i]->Transmit_now, run[i + 1], c) == if y.n <= m { e.ld } else { y.r }
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let now = u->Transmit_now;
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        reveal(unit_at);
        assert(old.slots.dom().contains(c));
    }
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_leads(old, u, new, w, w2, h, c);
    lemma_unit_grew(h, old, u, new, w, w2, j);
    let (xs, ys) = (recs_of(run, units, i), recs_of(run, units, i + 1));
    assert(recs_are(old.hist, w.ls, xs) && recs_are(new.hist, w2.ls, ys)) by {
        lemma_wrote_upto(h, cfg, run, units, i);
        lemma_wrote_upto(h, cfg, run, units, i + 1);
        reveal(led_at);
    }
    assert(world_ok(old, w) && who_kept(w, w2) && recs_told(old, w) && unit_ok(old, u, new) && unit_turn(old, u)) by {
        reveal(unit_at);
    }
    assert(old.slots.dom().contains(c));
    let m = w.ls[j].acts.len() as int;
    assert(ys[j] == rec_next(old, u, new, c, m, w2.ls[j].acts.len() as int, xs[j]));
    let (chain0, paths0) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let x0 = (chain0, paths0);
    assert(sends_chain(old, c, now, new, x0.0, x0.1));
    let (chain, paths) = chain_of(old, c, now, new);
    assert(conn_rec(old.hist, w.ls[j].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now));
    assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now)) by {
        reveal(conn_rec);
    }
    lemma_chain_on(old, c, now, new, chain, paths, m, xs[j], new.hist.len() - old.hist.len());
    let start = Rec { r: old.slots[c].q.h3s.conn.ld, addrs: old.slots[c].addrs, n: 0 };
    lemma_chain_rec_same(chain, old.slots[c].addrs, m, xs[j], 0, start, new.hist.len() - old.hist.len());
    assert(rec_told(old.hist, w.ls[j].acts, xs[j].r, xs[j].addrs, xs[j].n) && rec_told(new.hist, w2.ls[j].acts, ys[j].r, ys[j].addrs, ys[j].n)) by {
        reveal(recs_are);
    }
    ys[j]
}

/// The acts of a transmit unit.
pub proof fn lemma_transmit_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        0 <= j < led_of(run, units, i).0.ls.len() || 0 <= j < led_of(run, units, i + 1).0.ls.len(),
    ensures
        led_of(run, units, i).0.who.contains_key(units[i]->Transmit_slot),
        led_of(run, units, i + 1).0.who == led_of(run, units, i).0.who,
        led_of(run, units, i + 1).0.ls.len() == led_of(run, units, i).0.ls.len(),
        ({
            let (a, b) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
            &&& led_of(run, units, i).0.who[units[i]->Transmit_slot] != j ==> b == a
            &&& forall|v: int| a.len() <= v < b.len() ==> (#[trigger] b[v]) is Sent
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert(acts_as(w2, acts_next(run[i], units[i], run[i + 1], w))) by {
        reveal(led_next);
    }
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(run[i], units[i], run[i + 1]) && world_ok(run[i], w)) by {
        reveal(unit_at);
    }
    lemma_sent_slot(run[i], units[i], run[i + 1], w);
    lemma_sent_world(run[i], units[i], run[i + 1], w, j);
}

/// A transmit unit, of the worlds.
#[verifier::spinoff_prover]
proof fn lemma_sent_world(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        u is Transmit,
        w.who.contains_key(u->Transmit_slot),
        0 <= w.who[u->Transmit_slot] < w.ls.len(),
    ensures
        acts_next(old, u, new, w).who == w.who,
        acts_next(old, u, new, w).ls.len() == w.ls.len(),
        0 <= j < w.ls.len() ==> ({
            let (a, b) = (w.ls[j].acts, acts_next(old, u, new, w).ls[j].acts);
            &&& w.who[u->Transmit_slot] != j ==> b == a
            &&& forall|v: int| a.len() <= v < b.len() ==> (#[trigger] b[v]) is Sent
        }),
{
    reveal(moved_next);
    reveal(acts_next);
    let c = u->Transmit_slot;
    let k = new.hist.len() - old.hist.len();
    let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, u->Transmit_now, new));
    let v = acts_next(old, u, new, w);
    assert(v == moved_next(old, u, new, w));
    assert(v == sent_next(old, new, w, c, u->Transmit_now));
    assert(v == touched(old, new, w, c, xs));
    assert(v.ls =~= w.ls.update(w.who[c], more(w.ls[w.who[c]], xs)));
    if j == w.who[c] {
        let (a, b) = (w.ls[j].acts, v.ls[j].acts);
        assert(b == a + xs);
        assert forall|i: int| a.len() <= i < b.len() implies (#[trigger] b[i]) is Sent by {
            assert(b[i] == xs[i - a.len()]);
        }
    }
}

/// ... of a life whose connection is not open after it.
#[verifier::spinoff_prover]
proof fn lemma_right_transmit(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        all_right(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            all_right(h, cfg, ls[j], put_all(whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int)))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let y = lemma_transmit_ends(h, cfg, run, units, i, c);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_unit_at(h, cfg, run, units, i);
    assert(w2.ls.len() >= w.ls.len()) by {
        reveal(unit_at);
    }
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == a2[m + v]);
    }
    assert forall|v: int| 0 <= v < xs.len() && y.n <= m + v implies quit_act(#[trigger] xs[v]) by {
        reveal(closes_from);
        assert(xs[v] == a2[m + v]);
    }
    lemma_right_quits(h, cfg, l, b, xs);
}

/// `n` datagrams sent by a connection that had everything done, and then closes.
#[verifier::spinoff_prover]
proof fn lemma_right_mixed(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_settled(h, cfg, l, b),
        all_verdicts(h, cfg, l, b),
        all_due(h, cfg, l, b),
        all_lasting(h, cfg, l, b),
        rulings(h, cfg, l, x, b),
        0 <= n <= xs.len(),
        risen(h, b, xs.take(n)),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        forall|i: int| n <= i < xs.len() ==> quit_act(#[trigger] xs[i]),
    ensures
        all_right(h, cfg, l, put_all(b, xs)),
{
    hide(rulings);
    let zs = xs.take(n);
    assert(zs.take(n) =~= zs);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    lemma_settled_sent(h, cfg, l, x, b, zs, n);
    let g = b + zs;
    assert(still_on(b, g)) by {
        assert(g.take(b.len() as int) =~= b);
    }
    lemma_due_on(h, cfg, l, b, g);
    lemma_lasting_more(h, cfg, l, b, zs);
    lemma_right_settled(h, cfg, l, g);
    let us = xs.skip(n);
    assert forall|v: int| 0 <= v < us.len() implies quit_act(#[trigger] us[v]) && us[v] is Sent by {
        assert(us[v] == xs[n + v]);
    }
    lemma_right_quits(h, cfg, l, g, us);
    lemma_put_all_sent(g, us);
    lemma_put_all_sent(b, xs);
    assert(g + us =~= b + xs);
}

/// What such a unit sent before the connection ended, and the history that ended.
#[verifier::spinoff_prover]
pub proof fn lemma_ends_start(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let m = w.ls[j].acts.len() as int;
            starts_at(h, y.r, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], w2.ls[j].acts.skip(m).take(y.n - m), y.addrs)
        }),
        sents(run[i].slots[c].q.h3s.conn.ld.steps).len() == flights(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]).len(),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j]);
    let m = a.len() as int;
    let zs = a2.skip(m).take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_whole_flights(h, w.ls, whole_of(run, units, i), j);
    lemma_unit_at(h, cfg, run, units, i);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i + 1);
    lemma_told_last(h, run[i], w, c);
    assert(a2.take(y.n) =~= a + zs);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_flights_cat(h, a, zs);
    lemma_ends_flights(run[i + 1], w2, h, j, y.n);
    assert(starts_at(h, y.r, true, e.steps.len() as int, b, zs, y.addrs)) by {
        assert(all_judged(h, b) && agrees(b, e, e.steps.len() as int)) by {
            reveal(judged_at);
            reveal(wholes);
        }
        lemma_agrees_grew(b, e, y.r);
        reveal(starts_at);
    }
}

/// What such a unit sent before the connection ended has numbers above every one named.
#[verifier::spinoff_prover]
pub proof fn lemma_ends_risen(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let m = w.ls[j].acts.len() as int;
            let b = whole_of(run, units, i)[j];
            risen(h, b, w2.ls[j].acts.skip(m).take(y.n - m)) && rulings(h, cfg, ls[j], x, b)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let zs = a2.skip(m).take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    lemma_home_upto(h, cfg, ls, run, units, i, x);
    assert(sync(h, cfg, l, b, e.now_state(), 0, x)) by {
        reveal(home_at);
        reveal(home_slot);
    }
    assert(rulings(h, cfg, l, x, b)) by {
        reveal(sync);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_risen(h, cfg, l, e, y.r, true, b, zs, y.addrs, x);
}

/// The packets that a life of view `s` sent are the same in a longer history.
pub proof fn lemma_ends_flights(s: SpecServer, w: World, h: Seq<Ev>, j: int, n: int)
    requires
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        0 <= j < w.ls.len(),
        0 <= n <= w.ls[j].acts.len(),
    ensures
        flights(h, w.ls[j].acts.take(n)) == flights(s.hist, w.ls[j].acts.take(n)),
{
    lemma_owned_in(s, w, j);
    let (a, b) = (w.ls[j].acts, w.ls[j].acts.take(n));
    assert(acts_in(s.hist, b)) by {
        assert forall|i: int, at: int| 0 <= i < b.len() && #[trigger] takes(b[i], at) implies 0 <= at < s.hist.len() by {
            assert(takes(a[i], at));
        }
    }
    assert(b.take(b.len() as int) =~= b);
    lemma_flights_on(s.hist, h, b, b);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// ... of a life whose connection is not open after the unit.
#[verifier::spinoff_prover]
proof fn lemma_right_closed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        !(led(led_of(run, units, i + 1).0, j) && run[i + 1].slots[leader(led_of(run, units, i + 1).0, j)].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            j < w.ls.len() ==> stayed(h, w, j, x) && tps_as(w, ls) && all_right(h, cfg, ls[j], fs[j])
        }),
    ensures
        all_right(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let k = i + 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    lemma_unit_grew(h, old, u, new, w, w2, j);
    let (b, n) = if j < w.ls.len() { (whole_of(run, units, i)[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    let ended = u is Transmit && j < w.ls.len() && w.who.contains_key(u->Transmit_slot) && w.who[u->Transmit_slot] == j
        && old.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open && !(new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open);
    if ended {
        crate::ending_home::lemma_ended_right(h, cfg, ls, run, units, i, u->Transmit_slot, x);
    } else {
        assert(!crate::judged_run::ends_here(old, u, new, w2, j)) by {
            if crate::judged_run::ends_here(old, u, new, w2, j) {
                lemma_transmit_acts(h, cfg, run, units, i, j);
                assert(w2.who[leader(w2, j)] == j);
            }
        }
        crate::judged_run::lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        if j >= w.ls.len() {
            reveal(all_right);
        }
        lemma_plain_upto(h, cfg, run, units, k);
        if u is Transmit {
            lemma_transmit_acts(h, cfg, run, units, i, j);
            let c = u->Transmit_slot;
            if w.who[c] == j {
                lemma_leads(old, u, new, w, w2, h, c);
                lemma_right_transmit(h, cfg, ls, run, units, i, c, x);
            } else {
                assert(xs =~= Seq::<Act>::empty());
            }
        } else {
            assert forall|v: int| 0 <= v < xs.len() implies quit_act(#[trigger] xs[v]) by {
                assert(xs[v] == w2.ls[j].acts[n + v]);
                reveal(all_plain);
                reveal(plain_acts);
                assert(plain_acts(w2.ls[j].acts));
            }
            lemma_right_quits(h, cfg, ls[j], b, xs);
        }
    }
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_right_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        all_right(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if led(w2, j) && run[k].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        lemma_home_settled(h, cfg, ls, run, units, k, leader(w2, j), x);
        lemma_due_upto(h, cfg, ls, run, units, k, j, x);
        lemma_lasting_upto(h, cfg, ls, run, units, k, j, x);
        lemma_right_settled(h, cfg, ls[j], whole_of(run, units, k)[j]);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let w = led_of(run, units, i).0;
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(old, w) && grows(w.ls, w2.ls)) by {
            reveal(unit_at);
        }
        lemma_unit_grew(h, old, u, new, w, w2, j);
        if j < w.ls.len() {
            assert(acts_as(w2, acts_next(old, u, new, w))) by {
                reveal(led_next);
            }
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            assert forall|i: int| 0 <= i < w.ls.len() implies (#[trigger] w.ls[i]).tp == ls[i].tp by {
                assert(life_grows(w.ls[i], w2.ls[i]));
            }
            lemma_right_upto(h, cfg, ls, run, units, i, j, x);
        }
        lemma_right_closed(h, cfg, ls, run, units, i, j, x);
    }
}

/// A transmit is of a slot there is, which leads a life.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_slot(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        u is Transmit,
    ensures
        w.who.contains_key(u->Transmit_slot),
        0 <= w.who[u->Transmit_slot] < w.ls.len(),
{
    assert(old.slots.dom().contains(u->Transmit_slot));
}

/// At the end: a life whose client stayed, by what the history says came for it, stayed by what the run does.
#[verifier::spinoff_prover]
pub proof fn lemma_stayed_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
{
    let (l, m) = (ls[j], whole(run, units, ls)[j]);
    let w = led_of(run, units, units.len() as int).0;
    crate::attributed::lemma_for_upto(h, cfg, run, units, units.len() as int, ls);
    assert(same_life(l, m)) by {
        reveal(same_lives);
    }
    assert(w.ls == ls) by {
        reveal(lives_are);
    }
    assert(homebody(h, l.acts, x)) by {
        assert(homebody(h, m.acts, x)) by {
            reveal(homebody);
        }
        reveal(same_life);
        lemma_home_strip(h, l.acts, x);
        lemma_home_strip(h, m.acts, x);
        lemma_plain_upto(h, cfg, run, units, units.len() as int);
        assert(plain_acts(l.acts)) by {
            reveal(all_plain);
        }
        reveal(plain_acts);
        assert forall|i: int| 0 <= i < l.acts.len() implies !(#[trigger] l.acts[i] is Path) by {
            assert(!is_rec(l.acts[i]));
        }
    }
    assert(life_timed(h, l) && life_timed(h, m));
    assert forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv implies ev_peer(h[at]) == x by {
        lemma_owner_in(h, cfg, run, units, at);
        assert(came_for(h, l, at)) by {
            reveal(crate::attributed::all_for);
        }
        crate::blind::lemma_blind_came_same(h, l, m, at);
    }
    reveal(stayed);
}

/// The acts at view `k` without loss recovery's stayed at home if those with them did.
#[verifier::spinoff_prover]
proof fn lemma_body_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        homebody(h, whole_of(run, units, k)[j], x),
    ensures
        homebody(h, led_of(run, units, k).0.ls[j].acts, x),
{
    hide(server_ok_run);
    let (b, a) = (led_of(run, units, k).0.ls[j].acts, whole_of(run, units, k)[j]);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(b)) by {
        reveal(wholes);
    }
    lemma_home_strip(h, b, x);
    lemma_home_strip(h, a, x);
    lemma_plain_upto(h, cfg, run, units, k);
    assert(plain_acts(b)) by {
        reveal(all_plain);
    }
    reveal(plain_acts);
    assert forall|i: int| 0 <= i < b.len() implies !(#[trigger] b[i] is Path) by {
        assert(!is_rec(b[i]));
    }
}

/// The datagrams view `k` has given to life `j` came for it.
#[verifier::spinoff_prover]
proof fn lemma_owned_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, j: int, k: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|i: int| 0 <= i < ls.len() ==> ticks_ok(h, #[trigger] ls[i]),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        same_life(ls[j], m),
        life_timed(h, ls[j]),
        life_timed(h, m),
        forall|e: int| 0 <= e < run[k].hist.len() && #[trigger] h[e] is Recv && came_for(h, m, e) ==> ev_peer(h[e]) == x,
    ensures
        forall|at: int| #[trigger]
            led_of(run, units, k).0.owner.contains_key(at) && led_of(run, units, k).0.owner[at] == j && h[at] is Recv ==> ev_peer(h[at]) == x,
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    crate::attributed::lemma_for_upto(h, cfg, run, units, k, ls);
    crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    assert forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv implies ev_peer(h[at]) == x by {
        assert(0 <= at < run[k].hist.len());
        assert(came_for(h, ls[j], at)) by {
            reveal(crate::attributed::all_for);
        }
        crate::blind::lemma_blind_came_same(h, ls[j], m, at);
    }
}

/// ... and at view `k`: a life whose client had not moved by then.
#[verifier::spinoff_prover]
pub proof fn lemma_stayed_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, j: int, k: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|i: int| 0 <= i < ls.len() ==> ticks_ok(h, #[trigger] ls[i]),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        j < led_of(run, units, k).0.ls.len(),
        same_life(ls[j], m),
        life_timed(h, ls[j]),
        life_timed(h, m),
        stayed_till(h, m, whole_of(run, units, k)[j], run[k].hist.len() as int, x),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
{
    hide(server_ok_run);
    hide(run_ok);
    assert(homebody(h, whole_of(run, units, k)[j], x)) by {
        reveal(homebody);
    }
    lemma_body_till(h, cfg, run, units, j, k, x);
    lemma_owned_till(h, cfg, run, units, ls, m, j, k, x);
    reveal(stayed);
}

proof fn lemma_owner_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        led_of(run, units, units.len() as int).0.owner.contains_key(at),
    ensures
        0 <= at < h.len(),
{
    hide(server_ok_run);
    crate::home_pto::lemma_view_in(h, cfg, run, units, units.len() as int);
}

/// One life at the end.
#[verifier::spinoff_prover]
proof fn lemma_right_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        all_right(h, cfg, whole(run, units, ls)[j], whole(run, units, ls)[j].acts),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    lemma_right_upto(h, cfg, ms, run, units, n, j, x);
}

proof fn lemma_timed_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        accounts_woven(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        life_timed(h, ls[j]),
{
}

/// What came for the lives came for the whole ones.
#[verifier::spinoff_prover]
proof fn lemma_let_came(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, o: Map<int, int>, j: int)
    requires
        same_lives(ls, ms),
        crate::attributed::all_for(h, ls, o),
        0 <= j < ls.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
    ensures
        forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv ==> came_for(h, ms[j], at),
{
    hide(came_for);
    hide(life_timed);
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv implies came_for(h, ms[j], at) by {
        assert(came_for(h, ls[j], at)) by {
            reveal(crate::attributed::all_for);
        }
        crate::blind::lemma_blind_came_same(h, ls[j], ms[j], at);
    }
}

proof fn lemma_let_owner(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
    ensures
        crate::attributed::all_for(h, ls, led_of(run, units, units.len() as int).0.owner),
{
    crate::attributed::lemma_for_upto(h, cfg, run, units, units.len() as int, ls);
}

proof fn lemma_let_home(h: Seq<Ev>, l: Life, x: Addr)
    requires
        one_address(h, l, x),
    ensures
        homebody(h, l.acts, x),
{
    reveal(homebody);
}

#[verifier::spinoff_prover]
proof fn lemma_let_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        crate::home_room::all_roomy(h, led_of(run, units, units.len() as int).0.owner, j, whole(run, units, ls)[j].acts, x),
{
    let n = units.len() as int;
    let w = led_of(run, units, n).0;
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(w.ls == ls) by {
        reveal(lives_are);
    }
    crate::home_room::lemma_roomy_upto(h, cfg, run, units, n, j, x, w.owner);
}

proof fn lemma_let_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, o: Map<int, int>, j: int, x: Addr)
    requires
        same_lives(ls, ms),
        crate::attributed::all_for(h, ls, o),
        0 <= j < ls.len(),
        ls[j].acts.len() > 0 ==> ls[j].acts[0] is Opened || ls[j].acts[0] is Refused,
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        one_address(h, ms[j], x),
        crate::home_room::all_roomy(h, o, j, ms[j].acts, x),
    ensures
        probes_let(h, cfg, ms[j]),
{
    lemma_let_came(h, ls, ms, o, j);
    lemma_let_home(h, ms[j], x);
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    reveal(same_life);
    lemma_strip_len(ls[j].acts);
    lemma_strip_len(ms[j].acts);
    if ms[j].acts.len() > 0 {
        assert(blank(ms[j].acts[0]) == blank(ls[j].acts[0]));
    }
    crate::home_room::lemma_probes_let(h, cfg, ms[j], o, j, x);
}

/// ... and no probe timeout of it expired while the amplification limit let nothing go.
#[verifier::spinoff_prover]
proof fn lemma_let_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        probes_let(h, cfg, whole(run, units, ls)[j]),
{
    lemma_let_whole(h, cfg, run, units, ls, j, x);
    lemma_let_owner(h, cfg, run, units, ls);
    lemma_timed_of(h, cfg, ls, j);
    lemma_timed_of(h, cfg, whole(run, units, ls), j);
    assert(ticks_ok(h, ls[j]));
    lemma_let_of(h, cfg, ls, whole(run, units, ls), led_of(run, units, units.len() as int).0.owner, j, x);
}

/// ... and its window grew only if it was used.
#[verifier::spinoff_prover]
proof fn lemma_grows_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        grows_met(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    crate::home_used::lemma_met_upto(h, cfg, ms, run, units, n, j, x);
    assert(crate::home_full::all_met(h, cfg, ms[j], ms[j].acts, x)) by {
        reveal(crate::home_used::view_met);
    }
    lemma_rise_of(h, cfg, ms, j);
    crate::home_full::lemma_grows_met(h, cfg, ms[j], x);
}

/// ... and no wait of it while it was open was set to end after its deadlines.
#[verifier::spinoff_prover]
proof fn lemma_woken_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        woken_by(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    if moved_about(h, ls[j]) {
        assert(same_life(ls[j], ms[j])) by {
            reveal(same_lives);
        }
        crate::blind_gone::lemma_moved(h, ls[j], ms[j]);
        assert(false);
    }
    crate::slept::lemma_woken(h, cfg, run, units, ls, ms, j, x);
}

/// ... or with something received or decided left to do.
#[verifier::spinoff_prover]
proof fn lemma_rests_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        one_clock(h),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        rests(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(crate::home_sent::outs_as(led_of(run, units, n).0, ms));
    assert(crate::home_begun::begun_as(led_of(run, units, n).0, ms));
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    crate::resting::lemma_rests(h, cfg, run, units, ls, ms, j, x);
}

/// At each view of the run, a client that had not moved by then had stayed.
#[verifier::spinoff_prover]
pub proof fn lemma_stays_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|i: int| 0 <= i < ls.len() ==> ticks_ok(h, #[trigger] ls[i]),
        0 <= j < ls.len(),
        same_life(ls[j], whole(run, units, ls)[j]),
        life_timed(h, ls[j]),
        life_timed(h, whole(run, units, ls)[j]),
    ensures
        crate::resting::stays_till_all(h, run, units, whole(run, units, ls)[j], j),
{
    hide(server_ok_run);
    hide(run_ok);
    let ms = whole(run, units, ls);
    assert forall|k: int, x: Addr| 0 <= k <= units.len() && j < led_of(run, units, k).0.ls.len() && #[trigger] stayed_till(
        h,
        ms[j],
        whole_of(run, units, k)[j],
        run[k].hist.len() as int,
        x,
    ) implies stayed(h, led_of(run, units, k).0, j, x) by {
        lemma_stayed_till(h, cfg, run, units, ls, ms[j], j, k, x);
    }
    reveal(crate::resting::stays_till_all);
}

#[verifier::spinoff_prover]
proof fn lemma_anywhere_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        one_clock(h),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= j < ls.len(),
    ensures
        rests_anywhere(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(life_timed(h, ls[j]) && life_timed(h, ms[j])) by {
        reveal(accounts_woven);
    }
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(crate::home_begun::begun_as(led_of(run, units, n).0, ms));
    assert(crate::home_sent::outs_as(led_of(run, units, n).0, ms));
    assert forall|i: int| 0 <= i < ls.len() implies ticks_ok(h, #[trigger] ls[i]) by {
        reveal(accounts_woven);
    }
    lemma_stays_till(h, cfg, run, units, ls, j);
    crate::resting::lemma_rests_everywhere(h, cfg, run, units, ls, ms, j);
}

proof fn lemma_rise_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        accounts_woven(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        apart_all(pkts(h, ls[j].acts)),
{
    crate::home_full::lemma_rise_apart(h, ls[j]);
}

/// ... and its state was dropped no sooner than its idle timeout allowed, if that is why.
#[verifier::spinoff_prover]
proof fn lemma_waited_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        gone_waited(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    crate::gone_waited::lemma_lift_waited(h, cfg, run, units, ls, ms, j, x);
}

/// ... and if it ended by itself its state was kept for three probe timeouts.
#[verifier::spinoff_prover]
proof fn lemma_kept_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        gone_kept(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    crate::gone_lift::lemma_lift_kept(h, cfg, run, units, ls, ms, j, x);
}

/// ... and so it was if it ended for the last packet it took.
#[verifier::spinoff_prover]
proof fn lemma_took_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        gone_took(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    crate::gone_first::lemma_lift_took(h, cfg, run, units, ls, ms, j, x);
}

/// `recovery_proved` of the whole lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_recovery_proved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        one_clock(h),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
    ensures
        recovery_proved(h, cfg, whole(run, units, ls)),
{
    reveal(rulings_kept);
    let ms = whole(run, units, ls);
    lemma_decided_proved(h, cfg, run, units, ls);
    assert forall|j: int| 0 <= j < ms.len() implies rulings_kept(h, cfg, #[trigger] ms[j]) by {
        assert forall|x: Addr| #[trigger] one_address(h, ms[j], x) implies forall|i: int|
            0 <= i < ms[j].acts.len() ==> #[trigger] ruled_right(h, cfg, ms[j], ms[j].acts, i) by {
            lemma_right_end(h, cfg, run, units, ls, j, x);
            reveal(all_right);
        }
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies probes_let(h, cfg, ms[j]) by {
        lemma_let_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies grows_met(h, cfg, ms[j]) by {
        lemma_grows_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies woken_by(h, cfg, ms[j]) by {
        lemma_woken_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies crate::fits_run::all_fits(h, cfg, ms[j], x, ms[j].acts) by {
        crate::fits_run::lemma_fits_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int| 0 <= j < ms.len() implies rests_anywhere(h, cfg, #[trigger] ms[j]) by {
        lemma_anywhere_end(h, cfg, run, units, ls, j);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies gone_waited(h, cfg, ms[j]) by {
        lemma_waited_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies rests(h, cfg, ms[j]) by {
        lemma_rests_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies gone_kept(h, cfg, ms[j]) by {
        lemma_kept_end(h, cfg, run, units, ls, j, x);
    }
    assert forall|j: int, x: Addr| 0 <= j < ms.len() && #[trigger] one_address(h, ms[j], x) implies gone_took(h, cfg, ms[j]) by {
        lemma_took_end(h, cfg, run, units, ls, j, x);
    }
}

} // verus!

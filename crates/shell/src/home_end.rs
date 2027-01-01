//! What is proved of loss recovery's acts at a view of an open connection (`settling.rs`), of the whole lives at the end of a run: the clause
//! `master::rulings_kept`. A connection that ended did no more of recovery, and sent closes alone (`master::quits`); what it sent before that in
//! the unit that ended it, it sent settled.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home_log::*;
use crate::late::given_too;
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
#[cfg(verus_keep_ghost)]
use quictls::qsg::fed_one::{fed_cut, last_got};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frames, ld_upto, of_kind};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::ack_tp_in;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::lossless;
use crate::wrote::*;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::{lemma_polls_none, lemma_polls_then, polls_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, lemma_grew_refl, lemma_grew_trans, sents, LdRun};
use quic::route::ConnId;
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use crate::theorem::delivered;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::lemma_lossless_none;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_steps_kept;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, bad_ok, got_ok, got_pkts, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::initials_early;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::log_by;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use tls::config::SpecCertChain;
use quictls::glue::TlsCall;
use quic::api_spec::conn_api::route_spec;
use crate::h3_told::is_said;
use crate::home_room::lemma_has_rs;
#[cfg(verus_keep_ghost)]
use crate::live_rx::opened_live;
#[cfg(verus_keep_ghost)]
use crate::heard_step::{heard_ok, slot_told};
#[cfg(verus_keep_ghost)]
use crate::h3_told::lemma_moved;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::lone;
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
pub(crate) proof fn lemma_chain_on(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, x: Rec, i: int)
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

/// `chain_rec` finds no state before the last one that is open.
pub proof fn lemma_chain_rec_last(chain: Seq<SpecQuicServer>, addrs: Map<PathId, Addr>, m: int, x: Rec, i: int)
    ensures
        forall|v: int| 0 < v <= i && (#[trigger] chain[v]).h3s.conn.v_phase_spec() is Open ==> chain_rec(chain, addrs, m, x, i).n >= m + v,
    decreases i,
{
    if i > 0 {
        lemma_chain_rec_last(chain, addrs, m, x, i - 1);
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
            // ... and no datagram after it left the connection open
            &&& forall|v: int| 0 < v <= run[i + 1].hist.len() - run[i].hist.len()
                && (#[trigger] chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[v]).h3s.conn.v_phase_spec() is Open ==> y.n >= m + v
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
    lemma_chain_rec_last(chain, old.slots[c].addrs, m, xs[j], new.hist.len() - old.hist.len());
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
// The datagram that ended a connection
// =====================================================================================================================

/// Once recovery's history up to the ending packet is woven, what the datagram did after joins the life as it is.
pub proof fn lemma_heard_shut(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>, us: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        stop(r, false, o, zs, zs.len() as int) == r.steps.len(),
        forall|v: int| 0 <= v < us.len() ==> !is_rec(#[trigger] us[v]),
    ensures
        woven(r, addrs, false, o, b, zs + us) == put_all(woven(r, addrs, false, o, b, zs), us),
{
    let (xs, k, len) = (zs + us, zs.len() as int, r.steps.len() as int);
    lemma_rx_weave_shut(r, addrs, o, b, zs, us, us.len() as int);
    assert(us.take(us.len() as int) =~= us);
    lemma_rx_stop_shut(r, o, zs, us, us.len() as int);
    assert(run_acts(r, addrs, len, len) =~= Seq::<Act>::empty());
    let f = weave(r, addrs, false, o, b, xs, xs.len() as int);
    assert(join(f, Seq::<Act>::empty()) =~= f);
}

proof fn lemma_rx_marks_first(zs: Seq<Act>, us: Seq<Act>, n: int)
    requires
        0 <= n <= zs.len(),
    ensures
        marks_in(zs + us, false, n) == marks_in(zs, false, n),
    decreases n,
{
    if n > 0 {
        lemma_rx_marks_first(zs, us, n - 1);
        assert((zs + us)[n - 1] == zs[n - 1]);
    }
}

proof fn lemma_rx_marks_grow(xs: Seq<Act>, m: int, n: int)
    requires
        0 <= m <= n,
    ensures
        marks_in(xs, false, m) <= marks_in(xs, false, n),
    decreases n - m,
{
    if m < n {
        lemma_rx_marks_grow(xs, m, n - 1);
    }
}

proof fn lemma_rx_stop_shut(r: LdRun, o: int, zs: Seq<Act>, us: Seq<Act>, v: int)
    requires
        0 <= o <= r.steps.len(),
        0 <= v <= us.len(),
        stop(r, false, o, zs, zs.len() as int) == r.steps.len(),
    ensures
        stop(r, false, o, zs + us, zs.len() + v) == r.steps.len(),
{
    let (xs, k) = (zs + us, zs.len() as int);
    lemma_rx_marks_first(zs, us, k);
    lemma_rx_marks_grow(xs, k, k + v);
    crate::judged_run::lemma_nth_mono(r.steps, false, o, marks_in(xs, false, k), marks_in(xs, false, k + v));
}

pub(crate) proof fn lemma_rx_weave_first(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>, us: Seq<Act>, n: int)
    requires
        0 <= n <= zs.len(),
    ensures
        weave(r, addrs, false, o, b, zs + us, n) == weave(r, addrs, false, o, b, zs, n),
    decreases n,
{
    lemma_rx_marks_first(zs, us, n);
    if n > 0 {
        lemma_rx_weave_first(r, addrs, o, b, zs, us, n - 1);
        lemma_rx_marks_first(zs, us, n - 1);
        assert((zs + us)[n - 1] == zs[n - 1]);
    }
}

proof fn lemma_rx_weave_shut(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>, us: Seq<Act>, v: int)
    requires
        0 <= o <= r.steps.len(),
        0 <= v <= us.len(),
        stop(r, false, o, zs, zs.len() as int) == r.steps.len(),
        forall|t: int| 0 <= t < us.len() ==> !is_rec(#[trigger] us[t]),
    ensures
        weave(r, addrs, false, o, b, zs + us, zs.len() + v) == put_all(woven(r, addrs, false, o, b, zs), us.take(v)),
    decreases v,
{
    let (xs, k, len) = (zs + us, zs.len() as int, r.steps.len() as int);
    let g = woven(r, addrs, false, o, b, zs);
    assert(run_acts(r, addrs, len, len) =~= Seq::<Act>::empty());
    if v == 0 {
        lemma_rx_weave_first(r, addrs, o, b, zs, us, k);
        let f = weave(r, addrs, false, o, b, zs, k);
        assert(join(f, Seq::<Act>::empty()) =~= f);
        assert(us.take(0) =~= Seq::<Act>::empty());
    } else {
        lemma_rx_weave_shut(r, addrs, o, b, zs, us, v - 1);
        lemma_rx_stop_shut(r, o, zs, us, v - 1);
        lemma_rx_stop_shut(r, o, zs, us, v);
        let f = put(weave(r, addrs, false, o, b, xs, k + v - 1), xs[k + v - 1]);
        assert(join(f, Seq::<Act>::empty()) =~= f);
        assert(xs[k + v - 1] == us[v - 1]);
        assert(us.take(v).drop_last() =~= us.take(v - 1) && us.take(v).last() == us[v - 1]);
    }
}

/// The acts of the first `j` entries of a log are the first of those of all of it, and of the log cut there.
pub(crate) proof fn lemma_front_acts(chains: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int, k: int, j: int, at: int, rd: int, m: nat)
    requires
        acts_ok(chains, tp, log),
        0 <= n,
        0 <= k <= j <= log.len(),
    ensures
        log_acts(log.take(j), n, k, at, rd, m) == log_acts(log, n, k, at, rd, m),
    decreases k,
{
    if k > n && k > 0 {
        lemma_front_acts(chains, tp, log, n, k - 1, j, at, rd, m);
        let e = log[k - 1];
        assert(log.take(j)[k - 1] == e);
        assert(may_follow(chains, tp, log.take(k - 1), e)) by {
            reveal(acts_ok);
        }
        assert(seen_acts(log.take(j), n, e, m) == seen_acts(log, n, e, m)) by {
            assert(log.take(j).take(n) =~= log.take(n));
            match e {
                TlsCall::Got { d, off, gen, seen, p } => {
                    assert(seen <= k - 1) by {
                        reveal(got_ok);
                        reveal(may_take);
                    }
                    assert(log.take(j).take(seen as int) =~= log.take(seen as int));
                },
                TlsCall::Bad { d, off, gen, seen, code, p } => {
                    assert(seen <= k - 1) by {
                        reveal(bad_ok);
                        reveal(may_take);
                    }
                    assert(log.take(j).take(seen as int) =~= log.take(seen as int));
                },
                _ => {},
            }
        }
    }
}

pub(crate) proof fn lemma_acts_front(log: Seq<TlsCall>, n: int, j: int, k: int, at: int, rd: int, m: nat)
    requires
        0 <= j <= k,
    ensures
        log_acts(log, n, j, at, rd, m).is_prefix_of(log_acts(log, n, k, at, rd, m)),
    decreases k - j,
{
    let a = log_acts(log, n, j, at, rd, m);
    if j < k {
        lemma_acts_front(log, n, j, k - 1, at, rd, m);
        let (c, d) = (log_acts(log, n, k - 1, at, rd, m), log_acts(log, n, k, at, rd, m));
        assert(c.is_prefix_of(d));
        assert(a =~= d.take(a.len() as int));
    } else {
        assert(a =~= a.take(a.len() as int));
    }
}

/// No act behind the one at `k` is a packet opened.
#[verifier::opaque]
pub open spec fn none_opened(xs: Seq<Act>, k: int) -> bool {
    forall|v: int| k < v < xs.len() ==> !((#[trigger] xs[v]) is Opened)
}

/// Behind the ending packet's act none is a packet opened: the connection takes none then (RFC 9000 §10.2).
proof fn lemma_acts_behind(log: Seq<TlsCall>, n: int, jc: int, k: int, at: int, rd: int, m: nat)
    requires
        0 <= n <= jc <= k <= log.len(),
        jc < log.len() ==> none_got(log, jc + 1),
    ensures
        forall|v: int| log_acts(log, n, jc, at, rd, m).len() < v < log_acts(log, n, k, at, rd, m).len() ==> !((#[trigger] log_acts(log, n, k, at, rd, m)[v]) is Opened),
    decreases k - jc,
{
    if k > jc {
        lemma_acts_behind(log, n, jc, k - 1, at, rd, m);
        lemma_acts_front(log, n, jc, k - 1, at, rd, m);
        if k - 1 > jc {
            assert(!(log[k - 1] is Got)) by {
                assert(none_got(log, jc + 1));
            }
        }
    }
}

/// The log of the call that ended it, up to the ending packet, over the history before that packet: what `home_log` asks of the two
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_front_runs(g: Rx, e: LdRun, r: LdRun, log: Seq<TlsCall>, srv: tls::api_spec::SpecTls, j: int)
    requires
        cut_at(g.m, r, log, g.n0, g.now, j, g.r),
        g.m == e || calm(e, g.m) && lossless(g.m, e.steps.len() as int),
        ld_ok(r),
        homed(r, 0),
        unreset(e),
        g.o == e.steps.len() && g.log == log.take(j) && g.p == 0,
        one_addr(g.addrs, 0, g.x),
        forall|k: int| g.n0 <= k < j && (#[trigger] log[k]) is Got ==> no_reply(log[k]->Got_p.frames),
        forall|k: int| g.n0 <= k < j && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(g.h, g.rd),
        homebody(g.h, log_acts(log, g.n0 as int, j, g.at, g.rd, g.cnt), g.x),
        acts_ok(g.cfg.chains, g.l.tp, log),
        ran_ok(log, srv),
        srv.cfg == g.cfg.chains && srv.tp == g.l.tp,
    ensures
        g.rx_runs(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
        g.all() == log_acts(log, g.n0 as int, j, g.at, g.rd, g.cnt),
        g.r.grew(e),
        r.grew(g.r),
{
    let (z, o, lg, n0) = (g.r, g.o, g.log, g.n0);
    let (cfg, l, m) = (g.cfg, g.l, g.m);
    assert(n0 <= j <= log.len() && log_ran(m, z, lg, n0, g.now));
    crate::ending_heard::lemma_cut_grew(m, r, log, n0, g.now, j, z);
    assert(unreset(m) && lossless(m, o) && m.grew(e) && forall|v: int| o <= v < m.steps.len() ==> !((#[trigger] m.steps[v]).act is Named) && !(
    m.steps[v].act is Sample) && !(m.steps[v].act is Acked)) by {
        if m == e {
            lemma_lossless_none(e, o);
            lemma_grew_refl(e);
        } else {
            lemma_unreset_calm(e, m);
            reveal(calm);
        }
    }
    lemma_grew_trans(e, m, z);
    assert(o <= m.steps.len() <= z.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert forall|v: int| o <= v < m.steps.len() implies !((#[trigger] z.steps[v]).act is Named) && !(z.steps[v].act is Sample) && !(
    z.steps[v].act is Acked) by {
        reveal(LdRun::grew);
        assert(z.steps.take(m.steps.len() as int)[v] == m.steps[v]);
    }
    crate::ending_heard::lemma_before_kept(r, z, 0);
    assert forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Got implies no_reply(lg[k]->Got_p.frames) by {
        assert(lg[k] == log[k]);
    }
    lemma_ran_unreset(m, z, lg, n0, g.now);
    lemma_slot_zero();
    lemma_steps_kept(e, z, r);
    assert forall|k: int| 0 <= k <= j implies #[trigger] log_acts(lg, n0 as int, k, g.at, g.rd, g.cnt) == log_acts(log, n0 as int, k, g.at, g.rd, g.cnt) by {
        lemma_front_acts(cfg.chains, l.tp, log, n0 as int, k, j, g.at, g.rd, g.cnt);
    }
    assert(g.all() == log_acts(log, n0 as int, j, g.at, g.rd, g.cnt));
    assert(acts_ok(cfg.chains, l.tp, lg)) by {
        reveal(acts_ok);
        assert forall|i: int| 0 <= i < lg.len() implies may_follow(cfg.chains, l.tp, lg.take(i), #[trigger] lg[i]) by {
            assert(lg.take(i) =~= log.take(i));
            assert(lg[i] == log[i]);
        }
    }
    assert forall|k: int| 0 <= k <= lg.len() implies tls_fold(cfg.chains, l.tp, #[trigger] lg.take(k)).1 == answers(lg.take(k)) by {
        assert(lg.take(k) =~= log.take(k));
        lemma_answered_at(log, srv, k);
    }
    assert forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Fed implies lg[k]->Fed_rand == tls_rand(g.h, g.rd) by {
        assert(lg[k] == log[k]);
    }
    reveal(Rx::rx_runs);
}

/// The acts before the datagram, over that history.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_front_begun(g: Rx, e: LdRun, log: Seq<TlsCall>, j: int)
    requires
        sync(g.h, g.cfg, g.l, g.b, e.now_state(), 0, g.x),
        g.b.len() > 0 && (g.b[0] is Opened || g.b[0] is Refused),
        time_of(g.h, g.b) == g.now,
        e.now_state().clock <= g.now,
        given_too(g.h, g.cfg, g.l, g.b, e.now_state()),
        all_judged(g.h, g.b),
        agrees(g.b, e, e.steps.len() as int),
        tied(sents(g.r.steps), flights(g.h, g.b), g.addrs),
        apart_all(pkts(g.h, g.b)),
        homebody(g.h, g.b, g.x),
        tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, log.take(g.n0 as int)),
        g.r.grew(e),
        sents(g.r.steps) == sents(e.steps),
        sents(g.r.steps.take(e.steps.len() as int)) == sents(g.r.steps),
        g.o == e.steps.len() && g.log == log.take(j) && g.p == 0 && g.n0 <= j <= log.len(),
    ensures
        g.begun(),
        g.time() == g.now,
{
    let (z, o, lg, a, n0) = (g.r, g.o, g.log, g.b, g.n0);
    lemma_slot_zero();
    assert(z.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    assert(g.time() == g.now);
    lemma_agrees_grew(a, e, z);
    assert(lg.take(n0 as int) =~= log.take(n0 as int));
    reveal(Rx::begun);
}

/// The front of the datagram, woven: what it says.
#[verifier::spinoff_prover]
proof fn lemma_front_says(g: Rx)
    requires
        g.rx_runs(),
        g.begun(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
    ensures
        ({
            let a = woven(g.r, g.addrs, false, g.o, g.b, g.all());
            &&& sync(g.h, g.cfg, g.l, a, g.r.now_state(), g.z(), g.x)
            &&& all_judged(g.h, a)
            &&& pkts(g.h, a) == pkts(g.h, g.b)
            &&& homebody(g.h, a, g.x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
        }),
        stop(g.r, false, g.o, g.all(), g.all().len() as int) == g.r.steps.len(),
{
    let (n, len) = (g.log.len() as int, g.r.steps.len() as int);
    lemma_unit_level(g);
    assert(g.log.take(n) =~= g.log);
    lemma_grew_refl(g.r);
    assert(g.cut(n, g.r)) by {
        reveal(Rx::rx_runs);
        reveal(Rx::cut);
    }
    lemma_level(g, n, g.r);
    let a = woven(g.r, g.addrs, false, g.o, g.b, g.all());
    let f = weave(g.r, g.addrs, false, g.o, g.b, g.all(), g.all().len() as int);
    assert(run_acts(g.r, g.addrs, len, len) =~= Seq::<Act>::empty());
    assert(join(f, Seq::<Act>::empty()) =~= f);
    assert(a == g.laid(n));
    assert(g.plain(n, a) && g.level(n, a, len));
    reveal(Rx::plain);
    reveal(Rx::level);
}

/// A datagram that ended the connection of life `j`: the front of what it did is ruled, and what comes after it is nothing a ruling is of.
#[verifier::spinoff_prover]
proof fn lemma_cut_split(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (zs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let (e, addrs) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let o = e.steps.len() as int;
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let a = woven(z, addrs, false, o, b, zs);
            &&& j < w.ls.len() && zs.is_prefix_of(xs)
            &&& none_opened(xs, zs.len() as int)
            &&& 0 <= o <= z.steps.len() && stop(z, false, o, zs, zs.len() as int) == z.steps.len()
            &&& pkts(h, a) == pkts(h, b)
            &&& homebody(h, a, x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& rulings(h, cfg, ls[j], x, a)
            &&& all_judged(h, a)
        }),
{
    if units[i] is Pump {
        lemma_pump_own(h, cfg, ls, run, units, i, j, x)
    } else {
        lemma_cut_kind(h, cfg, ls, run, units, i, j, x);
        lemma_dgram_split(h, cfg, ls, run, units, i, j, x)
    }
}

/// The unit that ends such a life is a datagram or a pump.
proof fn lemma_cut_kind(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        units[i] is Datagram || units[i] is Pump,
{
}

/// ... of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_dgram_split(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (zs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let (e, addrs) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let o = e.steps.len() as int;
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let a = woven(z, addrs, false, o, b, zs);
            &&& j < w.ls.len() && zs.is_prefix_of(xs)
            &&& none_opened(xs, zs.len() as int)
            &&& 0 <= o <= z.steps.len() && stop(z, false, o, zs, zs.len() as int) == z.steps.len()
            &&& pkts(h, a) == pkts(h, b)
            &&& homebody(h, a, x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& rulings(h, cfg, ls[j], x, a)
            &&& all_judged(h, a)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    lemma_cut_route(h, old, u, new, w, w2, j);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, u->Datagram_now, new, c));
    let (o, addrs) = (e.steps.len() as int, new.slots[c].addrs);
    let b = fs[j];
    lemma_viewed(h, cfg, ls, run, units, i, c, x);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let l = ls[j];
    assert(home_slot(h, cfg, l, old.slots[c], b, old.last_now, x));
    assert(sync(h, cfg, l, b, e.now_state(), 0, x) && b.len() > 0 && (b[0] is Opened || b[0] is Refused) && time_of(h, b) == old.last_now) by {
        reveal(home_slot);
    }
    if shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) {
        lemma_cut_own(h, cfg, ls, run, units, i, j, x)
    } else {
        lemma_cut_other(h, cfg, ls, run, units, i, j, x);
        Seq::empty()
    }
}


/// ... of a unit that is not the slot's own datagram: nothing of it was heard.
#[verifier::spinoff_prover]
proof fn lemma_cut_other(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            !(shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new))
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let (e, addrs) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let o = e.steps.len() as int;
            let b = whole_of(run, units, i)[j];
            let zs = Seq::<Act>::empty();
            &&& j < w.ls.len()
            &&& none_opened(led_of(run, units, i + 1).0.ls[j].acts.skip(w.ls[j].acts.len() as int), 0)
            &&& 0 <= o <= z.steps.len() && stop(z, false, o, zs, 0) == z.steps.len()
            &&& woven(z, addrs, false, o, b, zs) == b
            &&& pkts(h, b) == pkts(h, b)
            &&& homebody(h, b, x)
            &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused)
            &&& rulings(h, cfg, ls[j], x, b)
            &&& all_judged(h, b)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let now = u->Datagram_now;
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    lemma_cut_route(h, old, u, new, w, w2, j);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, now, new, c));
    let (o, addrs) = (e.steps.len() as int, new.slots[c].addrs);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (b, l) = (fs[j], ls[j]);
    let zs = Seq::<Act>::empty();
    assert(crate::woven::cut_history(old, now, new, c, z));
    let k = choose|k: int| #[trigger] crate::woven::cut_before(old, now, new, c, k, z);
    crate::ending_heard::lemma_cut_grew(e, e, q.log, p.log.len(), clamped(now, p.h3s.conn.now), k, z);
    assert(z.steps.len() == o) by {
        reveal(LdRun::grew);
    }
    crate::judged_run::lemma_nth_mono(z.steps, false, o, 0, 0);
    assert(stop(z, false, o, zs, 0) == z.steps.len()) by {
        assert(marks_in(zs, false, 0) == 0);
    }
    assert(woven(z, addrs, false, o, b, zs) =~= b) by {
        assert(weave(z, addrs, false, o, b, zs, 0) =~= b);
        assert(run_acts(z, addrs, o, o) =~= Seq::<Act>::empty());
    }
    lemma_cut_before(h, cfg, ls, run, units, i, j, x);
    lemma_cut_told(h, cfg, ls, run, units, i, j, x);
    assert(rulings(h, cfg, l, x, b)) by {
        reveal(sync);
    }
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_other_quiet(old, u, new, w, w2, c);
    assert(none_opened(w2.ls[j].acts.skip(w.ls[j].acts.len() as int), 0)) by {
        reveal(none_opened);
    }
}

/// A unit in which the slot heard nothing opens no packet for it.
#[verifier::spinoff_prover]
proof fn lemma_other_quiet(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        u is Datagram,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) && delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new)),
    ensures
        ({
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Opened)
        }),
{
    assert(!crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    crate::home_unit::lemma_more_quiet(old, u, new, w, w2, c);
    let j = w.who[c];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Opened) by {
        assert(sent_or_said(xs[v]));
    }
}

/// What the view before the unit says of the slot and its acts.
#[verifier::spinoff_prover]
proof fn lemma_cut_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (s, b, l) = (run[i].slots[c], whole_of(run, units, i)[j], ls[j]);
            let (p, e) = (s.q, s.q.h3s.conn.ld);
            &&& sync(h, cfg, l, b, e.now_state(), 0, x)
            &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused)
            &&& time_of(h, b) == run[i].last_now
            &&& lone(p, 0) && one_addr(s.addrs, 0, x) && unreset(e)
            &&& e.now_state().clock <= run[i].last_now && p.h3s.conn.now <= run[i].last_now
            &&& units[i] is Datagram ==> units[i]->Datagram_now == run[i].last_now
            &&& units[i] is Pump ==> units[i]->Pump_now == run[i].last_now
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    let (b, l) = (fs[j], ls[j]);
    let (p, e) = (old.slots[c].q, old.slots[c].q.h3s.conn.ld);
    assert(w.who.contains_key(c) && w.who[c] == j && old.slots[c].q.h3s.conn.v_phase_spec() is Open && stayed(h, w, j, x));
    crate::home_rtt::lemma_home_upto(h, cfg, ls, run, units, i, x);
    assert(home_slot(h, cfg, l, old.slots[c], b, old.last_now, x)) by {
        reveal(crate::home_rtt::home_at);
    }
    crate::home_tally::lemma_tally_upto(h, cfg, ls, run, units, i);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, i);
    assert(sync(h, cfg, l, b, e.now_state(), 0, x) && b.len() > 0 && (b[0] is Opened || b[0] is Refused) && time_of(h, b) == old.last_now
        && lone(p, 0) && one_addr(old.slots[c].addrs, 0, x) && unreset(e)) by {
        reveal(home_slot);
    }
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && old.hist.is_prefix_of(h)) by {
        reveal(unit_at);
        let (s, t) = (old.hist, new.hist);
        assert(h.take(s.len() as int) =~= t.take(s.len() as int));
    }
    assert(u is Datagram ==> u->Datagram_now == old.last_now);
    assert(u is Pump ==> u->Pump_now == old.last_now);
    assert(w.who.contains_key(c) && w.who[c] == j);
    assert(rec_at(p.h3s.conn, old.last_now)) by {
        assert(recs_told(old, w)) by {
            reveal(unit_at);
        }
        assert(conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now));
        reveal(conn_rec);
    }
}

/// ... and of the acts themselves.
#[verifier::spinoff_prover]
proof fn lemma_cut_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (b, l) = (whole_of(run, units, i)[j], ls[j]);
            let (p, e) = (run[i].slots[c].q, run[i].slots[c].q.h3s.conn.ld);
            &&& given_too(h, cfg, l, b, e.now_state())
            &&& all_judged(h, b)
            &&& agrees(b, e, e.steps.len() as int)
            &&& apart_all(pkts(h, b))
            &&& homebody(h, b, x)
            &&& tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, p.log)
            &&& p.tls.cfg == cfg.chains && p.tls.tp == l.tp
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    let (b, l) = (fs[j], ls[j]);
    let (p, e) = (old.slots[c].q, old.slots[c].q.h3s.conn.ld);
    assert(w.who.contains_key(c) && w.who[c] == j && old.slots[c].q.h3s.conn.v_phase_spec() is Open && stayed(h, w, j, x));
    crate::home_tally::lemma_tally_upto(h, cfg, ls, run, units, i);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && old.hist.is_prefix_of(h)) by {
        reveal(unit_at);
        let (s, t) = (old.hist, new.hist);
        assert(h.take(s.len() as int) =~= t.take(s.len() as int));
    }
    assert(w.ls[j].tp == l.tp);
    lemma_before_unit(h, cfg, l, old, w, fs, c, x);
    crate::home_rtt::lemma_tally_use(h, cfg, ls, old, w, fs, c);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(all_judged(h, b) && agrees(b, e, e.steps.len() as int)) by {
        reveal(judged_at);
        reveal(wholes);
    }
}

/// What the view before the datagram and the log say of the cut.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cut_facts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (r: (Rx, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
        }),
    ensures
        ({
            let (g, jc) = r;
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = cut_ld(old, u->Datagram_now, new, c);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
            let addrs = new.slots[c].addrs;
            let o = e.steps.len() as int;
            let zs = log_acts(q.log, g.n0 as int, jc, g.at, g.rd, g.cnt);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& g.h == h && g.cfg == cfg && g.l == ls[j] && g.r == z && g.addrs == addrs && g.x == x && g.b == whole_of(run, units, i)[j]
            &&& j < w.ls.len() && zs.is_prefix_of(xs)
            &&& none_opened(xs, zs.len() as int)
            &&& cut_at(e, r, q.log, g.n0, g.now, jc, g.r)
            &&& crate::woven::uncut(old, u->Datagram_now, new, c, z) ==> jc == q.log.len()
            &&& g.n0 == p.log.len() && g.at == old.hist.len() && g.rd == draw_ix(old.hist) && g.cnt == w.ls[j].acts.len()
            &&& ld_ok(r) && homed(r, 0) && unreset(e)
            &&& g.m == e && g.o == o && g.log == q.log.take(jc) && g.p == 0 && g.n0 <= jc <= q.log.len()
            &&& one_addr(g.addrs, 0, g.x)
            &&& forall|k: int| g.n0 <= k < jc && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames)
            &&& forall|k: int| g.n0 <= k < jc && (#[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == tls_rand(g.h, g.rd)
            &&& homebody(g.h, zs, g.x)
            &&& acts_ok(g.cfg.chains, g.l.tp, q.log)
            &&& ran_ok(q.log, q.tls)
            &&& q.tls.cfg == g.cfg.chains && q.tls.tp == g.l.tp
            &&& sync(g.h, g.cfg, g.l, g.b, e.now_state(), 0, g.x)
            &&& g.b.len() > 0 && (g.b[0] is Opened || g.b[0] is Refused)
            &&& time_of(g.h, g.b) == g.now
            &&& e.now_state().clock <= g.now
            &&& given_too(g.h, g.cfg, g.l, g.b, e.now_state())
            &&& all_judged(g.h, g.b)
            &&& agrees(g.b, e, e.steps.len() as int)
            &&& tied(sents(g.r.steps), flights(g.h, g.b), g.addrs)
            &&& apart_all(pkts(g.h, g.b))
            &&& homebody(g.h, g.b, g.x)
            &&& tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, q.log.take(g.n0 as int))
            &&& sents(g.r.steps) == sents(e.steps)
            &&& sents(g.r.steps.take(e.steps.len() as int)) == sents(g.r.steps)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let now = u->Datagram_now;
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, now, new, c));
    let (o, addrs) = (e.steps.len() as int, new.slots[c].addrs);
    let (b, l, n) = (fs[j], ls[j], w.ls[j].acts.len() as int);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let xs = w2.ls[j].acts.skip(n);
    lemma_cut_before(h, cfg, ls, run, units, i, j, x);
    lemma_cut_told(h, cfg, ls, run, units, i, j, x);
    let t = clamped(now, p.h3s.conn.now);
    assert(t == old.last_now && e.now_state().clock <= t);
    let (at, rd) = (old.hist.len() as int, draw_ix(old.hist));
    let jc = lemma_cut_log(h, cfg, ls, run, units, i, j, x);
    let n0 = p.log.len();
    let zs = log_acts(q.log, n0 as int, jc, at, rd, n as nat);
    lemma_cut_tied(h, cfg, run, units, i, j);
    let r = q.h3s.conn.ld;
    let g = Rx { h, cfg, l, r: z, addrs, p: 0, x, o, b, m: e, log: q.log.take(jc), n0, at, rd, cnt: n as nat, now: t };
    (g, jc)
}




/// `lemma_cut_said` for a pump: the acts of the entries it logged before its packet.
#[verifier::spinoff_prover]
proof fn lemma_pump_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr, jc: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Pump,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            &&& old.slots[c].q.log.len() <= jc <= new.slots[c].q.log.len()
            &&& jc < new.slots[c].q.log.len() ==> none_got(new.slots[c].q.log, jc + 1)
        }),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (at, rd) = (stash_ix(old.hist, led_of(run, units, i).0.owner, j, old.slots[c]), draw_ix(old.hist));
            let n = w.ls[j].acts.len() as int;
            let zs = log_acts(q.log, p.log.len() as int, jc, at, rd, n as nat);
            &&& j < w.ls.len()
            &&& zs.is_prefix_of(w2.ls[j].acts.skip(n))
            &&& none_opened(w2.ls[j].acts.skip(n), zs.len() as int)
            &&& homebody(h, zs, x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    assert(unit_ok(old, u, new) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    lemma_pumped_is(old, u, new);
    assert(pumped(old, u, new).0 == c) by {
        reveal(units_frame);
    }
    assert(hears(old, u, new, c)) by {
        reveal(hears);
    }
    assert(w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c] && w.who[c] == j);
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let (at, rd) = (stash_ix(old.hist, w.owner, j, old.slots[c]), draw_ix(old.hist));
    let n = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(n);
    let ys = heard_more(w.ls[j], p.log, q.log, at, rd);
    assert(xs == ys + ss);
    let n0 = p.log.len();
    let zs = log_acts(q.log, n0 as int, jc, at, rd, n as nat);
    lemma_cut_laid(q.log, n0 as int, jc, at, rd, n as nat, ss);
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    assert(n <= w2.ls[j].acts.len()) by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_front_home(h, w2.ls[j].acts, n, zs, x);
}

/// `lemma_cut_facts` for a pump: its history goes on from the backlog's step.
#[verifier::spinoff_prover]
proof fn lemma_pump_facts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (r: (Rx, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Pump,
    ensures
        ({
            let (g, jc) = r;
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = weave_ld(old, u, new, c);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
            let addrs = new.slots[c].addrs;
            let o = e.steps.len() as int;
            let zs = log_acts(q.log, g.n0 as int, jc, g.at, g.rd, g.cnt);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& g.h == h && g.cfg == cfg && g.l == ls[j] && g.r == z && g.addrs == addrs && g.x == x && g.b == whole_of(run, units, i)[j]
            &&& j < w.ls.len() && zs.is_prefix_of(xs)
            &&& none_opened(xs, zs.len() as int)
            &&& cut_at(g.m, r, q.log, g.n0, g.now, jc, g.r)
            &&& calm(e, g.m) && lossless(g.m, e.steps.len() as int)
            &&& g.n0 == p.log.len() && g.at == stash_ix(old.hist, led_of(run, units, i).0.owner, j, old.slots[c]) && g.rd == draw_ix(old.hist) && g.cnt == w.ls[j].acts.len()
            &&& ld_ok(r) && homed(r, 0) && unreset(e)
            &&& g.o == o && g.log == q.log.take(jc) && g.p == 0 && g.n0 <= jc <= q.log.len()
            &&& one_addr(g.addrs, 0, g.x)
            &&& forall|k: int| g.n0 <= k < jc && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames)
            &&& forall|k: int| g.n0 <= k < jc && (#[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == tls_rand(g.h, g.rd)
            &&& homebody(g.h, zs, g.x)
            &&& acts_ok(g.cfg.chains, g.l.tp, q.log)
            &&& ran_ok(q.log, q.tls)
            &&& q.tls.cfg == g.cfg.chains && q.tls.tp == g.l.tp
            &&& sync(g.h, g.cfg, g.l, g.b, e.now_state(), 0, g.x)
            &&& g.b.len() > 0 && (g.b[0] is Opened || g.b[0] is Refused)
            &&& time_of(g.h, g.b) == g.now
            &&& e.now_state().clock <= g.now
            &&& given_too(g.h, g.cfg, g.l, g.b, e.now_state())
            &&& all_judged(g.h, g.b)
            &&& agrees(g.b, e, e.steps.len() as int)
            &&& tied(sents(g.r.steps), flights(g.h, g.b), g.addrs)
            &&& apart_all(pkts(g.h, g.b))
            &&& homebody(g.h, g.b, g.x)
            &&& tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, q.log.take(g.n0 as int))
            &&& sents(g.r.steps) == sents(e.steps)
            &&& sents(g.r.steps.take(e.steps.len() as int)) == sents(g.r.steps)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let now = u->Pump_now;
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, weave_ld(old, u, new, c));
    let (o, addrs) = (e.steps.len() as int, new.slots[c].addrs);
    let (b, l, n) = (fs[j], ls[j], w.ls[j].acts.len() as int);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let xs = w2.ls[j].acts.skip(n);
    lemma_cut_before(h, cfg, ls, run, units, i, j, x);
    lemma_cut_told(h, cfg, ls, run, units, i, j, x);
    let t = clamped(now, p.h3s.conn.now);
    assert(t == old.last_now && e.now_state().clock <= t);
    let (at, rd) = (stash_ix(old.hist, w.owner, j, old.slots[c]), draw_ix(old.hist));
    lemma_cut_drew(h, cfg, run, units, i);
    let (jc, m) = lemma_pump_entry(h, cfg, ls, run, units, i, j, x);
    lemma_pump_said(h, cfg, run, units, i, j, x, jc);
    assert forall|k: int| p.log.len() <= k < jc && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        assert(q.log.take(jc)[k] == q.log[k]);
    }
    assert forall|k: int| p.log.len() <= k < jc && (#[trigger] q.log[k]) is Fed implies q.log[k]->Fed_rand == tls_rand(h, rd) by {
        reveal(log_by);
    }
    let n0 = p.log.len();
    let zs = log_acts(q.log, n0 as int, jc, at, rd, n as nat);
    lemma_cut_tied(h, cfg, run, units, i, j);
    let r = q.h3s.conn.ld;
    let g = Rx { h, cfg, l, r: z, addrs, p: 0, x, o, b, m, log: q.log.take(jc), n0, at, rd, cnt: n as nat, now: t };
    (g, jc)
}

/// ... and its pump woven.
#[verifier::spinoff_prover]
proof fn lemma_pump_own(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (zs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Pump,
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let (e, addrs) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let o = e.steps.len() as int;
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let a = woven(z, addrs, false, o, b, zs);
            &&& j < w.ls.len() && zs.is_prefix_of(xs)
            &&& none_opened(xs, zs.len() as int)
            &&& 0 <= o <= z.steps.len() && stop(z, false, o, zs, zs.len() as int) == z.steps.len()
            &&& pkts(h, a) == pkts(h, b)
            &&& homebody(h, a, x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& rulings(h, cfg, ls[j], x, a)
            &&& all_judged(h, a)
        }),
{
    hide(server_ok_run);
    let (g, jc) = lemma_pump_facts(h, cfg, ls, run, units, i, j, x);
    let c = leader(led_of(run, units, i + 1).0, j);
    let (p, q) = (run[i].slots[c].q, run[i + 1].slots[c].q);
    let zs = log_acts(q.log, g.n0 as int, jc, g.at, g.rd, g.cnt);
    lemma_front_all(g, p.h3s.conn.ld, q.h3s.conn.ld, q.log, q.tls, jc);
    lemma_slot_zero();
    assert(rulings(h, cfg, ls[j], x, woven(g.r, g.addrs, false, g.o, g.b, zs))) by {
        reveal(sync);
    }
    zs
}

/// ... of the slot's own datagram.
#[verifier::spinoff_prover]
proof fn lemma_cut_own(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (zs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c);
            let (e, addrs) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let o = e.steps.len() as int;
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let a = woven(z, addrs, false, o, b, zs);
            &&& j < w.ls.len() && zs.is_prefix_of(xs)
            &&& none_opened(xs, zs.len() as int)
            &&& 0 <= o <= z.steps.len() && stop(z, false, o, zs, zs.len() as int) == z.steps.len()
            &&& pkts(h, a) == pkts(h, b)
            &&& homebody(h, a, x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& rulings(h, cfg, ls[j], x, a)
            &&& all_judged(h, a)
        }),
{
    hide(server_ok_run);
    let (g, jc) = lemma_cut_facts(h, cfg, ls, run, units, i, j, x);
    let c = leader(led_of(run, units, i + 1).0, j);
    let (p, q) = (run[i].slots[c].q, run[i + 1].slots[c].q);
    let zs = log_acts(q.log, g.n0 as int, jc, g.at, g.rd, g.cnt);
    lemma_front_all(g, p.h3s.conn.ld, q.h3s.conn.ld, q.log, q.tls, jc);
    lemma_slot_zero();
    assert(rulings(h, cfg, ls[j], x, woven(g.r, g.addrs, false, g.o, g.b, zs))) by {
        reveal(sync);
    }
    zs
}

/// Before the datagram, the sends the history before the ending packet knows are tied to what was sent.
#[verifier::spinoff_prover]
proof fn lemma_cut_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            tied(sents(z.steps), flights(h, whole_of(run, units, i)[j]), run[i + 1].slots[c].addrs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let z = weave_ld(old, u, new, c);
    let (b, addrs) = (fs[j], new.slots[c].addrs);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::ending_heard::lemma_cut_starts(h, old, u, new, w, w2, fs, j);
    assert(tied(sents(z.steps), flights(h, b), addrs)) by {
        reveal(starts_at);
        assert(flights(h, b) + flights(h, xs) =~= flights(h, b));
    }
}

/// What the datagram added to the log, up to the ending packet at entry `jc`.
#[verifier::spinoff_prover]
proof fn lemma_cut_log(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (jc: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
        }),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
            let z = cut_ld(old, u->Datagram_now, new, c);
            let n0 = p.log.len();
            let (at, rd) = (old.hist.len() as int, draw_ix(old.hist));
            let n = w.ls[j].acts.len() as int;
            let zs = log_acts(q.log, n0 as int, jc, at, rd, n as nat);
            &&& j < w.ls.len()
            &&& zs.is_prefix_of(w2.ls[j].acts.skip(n))
            &&& none_opened(w2.ls[j].acts.skip(n), zs.len() as int)
            &&& homebody(h, zs, x)
            &&& cut_at(e, r, q.log, n0, clamped(u->Datagram_now, p.h3s.conn.now), jc, z)
            &&& crate::woven::uncut(old, u->Datagram_now, new, c, z) ==> jc == q.log.len()
            &&& n0 <= jc <= q.log.len()
            &&& q.log.take(n0 as int) == p.log
            &&& ld_ok(r) && homed(r, 0)
            &&& sents(r.steps) == sents(e.steps)
            &&& one_addr(new.slots[c].addrs, 0, x)
            &&& forall|k: int| n0 <= k < jc && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames)
            &&& forall|k: int| n0 <= k < jc && (#[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == tls_rand(h, rd)
            &&& acts_ok(q.tls.cfg, q.tls.tp, q.log)
            &&& ran_ok(q.log, q.tls)
            &&& q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (at, rd) = (old.hist.len() as int, draw_ix(old.hist));
    lemma_cut_drew(h, cfg, run, units, i);
    let jc = lemma_cut_entry(h, cfg, ls, run, units, i, j, x);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let n0 = p.log.len();
    assert forall|k: int| n0 <= k < jc && (#[trigger] q.log[k]) is Fed implies q.log[k]->Fed_rand == tls_rand(h, rd) by {
        reveal(log_by);
    }
    lemma_cut_said(h, cfg, run, units, i, j, x, jc);
    jc
}

/// The words the datagram drew are the history's.
#[verifier::spinoff_prover]
proof fn lemma_cut_drew(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Datagram || units[i] is Pump,
    ensures
        units[i] is Datagram ==> tls_rand(h, draw_ix(run[i].hist)) == units[i]->Datagram_rnd.tls,
        units[i] is Pump ==> tls_rand(h, draw_ix(run[i].hist)) == units[i]->Pump_rnd.tls,
{
    hide(server_ok_run);
    let (old, u) = (run[i], units[i]);
    lemma_unit_at(h, cfg, run, units, i);
    crate::wrote::lemma_led_heard(h, cfg, run, units, i);
    assert(unit_turn(old, u) && old.hist.is_prefix_of(h)) by {
        reveal(unit_at);
        let (s, t) = (old.hist, run[i + 1].hist);
        assert(h.take(s.len() as int) =~= t.take(s.len() as int));
    }
    lemma_drew_in(h, old, u, if u is Pump { u->Pump_rnd } else { u->Datagram_rnd });
}

/// The entry of the ending packet, and the log around it.
#[verifier::spinoff_prover]
proof fn lemma_cut_entry(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (jc: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
        }),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
            let z = cut_ld(old, u->Datagram_now, new, c);
            let n0 = p.log.len();
            &&& cut_at(e, r, q.log, n0, clamped(u->Datagram_now, p.h3s.conn.now), jc, z)
            &&& crate::woven::uncut(old, u->Datagram_now, new, c, z) ==> jc == q.log.len()
            &&& n0 <= jc <= q.log.len()
            &&& q.log.take(n0 as int) == p.log
            &&& log_by(p.log, q.log, Some(u->Datagram_d), u->Datagram_rnd.tls)
            &&& ld_ok(r) && homed(r, 0)
            &&& sents(r.steps) == sents(e.steps)
            &&& one_addr(new.slots[c].addrs, 0, x)
            &&& acts_ok(q.tls.cfg, q.tls.tp, q.log)
            &&& ran_ok(q.log, q.tls)
            &&& q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_cut_from_here(h, old, u, new, w, w2, j, x);
    lemma_cut_before(h, cfg, ls, run, units, i, j, x);
    lemma_has_rs(h, cfg, run, units, i, c);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(one_addr(old.slots[c].addrs, 0, from));
    lemma_dgram_heard(old, c, d, from, now, rnd, new);
    crate::ending_heard::lemma_cut_there(old, c, d, from, now, rnd, new);
    let z = cut_ld(old, now, new, c);
    let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    assert(crate::woven::cut_history(old, now, new, c, z));
    let jc = if crate::woven::uncut(old, now, new, c, z) {
        q.log.len() as int
    } else {
        choose|k: int| #[trigger] crate::woven::cut_before(old, now, new, c, k, z)
    };
    assert(cut_at(e, r, q.log, p.log.len(), clamped(now, p.h3s.conn.now), jc, z));
    assert(q.log.take(p.log.len() as int) =~= p.log) by {
        reveal(log_ext);
    }
    jc
}

/// ... of a pump: the kept packet it took is that entry, and no packet stands before it in what the pump logged.
#[verifier::spinoff_prover]
proof fn lemma_pump_entry(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (res: (int, LdRun))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Pump,
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
            let z = weave_ld(old, u, new, c);
            let n0 = p.log.len();
            let (jc, m) = res;
            &&& cut_at(m, r, q.log, n0, clamped(u->Pump_now, p.h3s.conn.now), jc, z)
            &&& calm(e, m) && lossless(m, e.steps.len() as int)
            &&& n0 <= jc < q.log.len()
            &&& none_got(q.log.take(jc), n0 as int)
            &&& none_got(q.log, jc + 1)
            &&& q.log.take(n0 as int) == p.log
            &&& log_by(p.log, q.log, stashed(p), u->Pump_rnd.tls)
            &&& ld_ok(r) && homed(r, 0)
            &&& sents(r.steps) == sents(e.steps)
            &&& one_addr(new.slots[c].addrs, 0, x)
            &&& acts_ok(q.tls.cfg, q.tls.tp, q.log)
            &&& ran_ok(q.log, q.tls)
            &&& q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_cut_before(h, cfg, ls, run, units, i, j, x);
    lemma_has_rs(h, cfg, run, units, i, c);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    let (k, m) = crate::ending_heard::lemma_pump_cut_there(old, u, new, c);
    let now = u->Pump_now;
    let z = pump_ld(old, now, new, c);
    lemma_pumped_is(old, u, new);
    let (d, ev, prog) = pumped(old, u, new);
    assert(d == c) by {
        reveal(units_frame);
    }
    crate::heard_step::lemma_pump_rx(p, now, u->Pump_rnd, q, ev, prog);
    assert(log_by(p.log, q.log, stashed(p), u->Pump_rnd.tls) && acts_ok(q.tls.cfg, q.tls.tp, q.log) && ran_ok(q.log, q.tls) && q.tls.cfg == p.tls.cfg
        && q.tls.tp == p.tls.tp) by {
        reveal(crate::heard_step::rx_stepped);
    }
    lemma_pump_at(p, q, k, m, now, new, old, c);
    assert(q.log.take(p.log.len() as int) =~= p.log) by {
        reveal(log_ext);
    }
    assert(p.log.len() <= k < q.log.len() && none_got(q.log.take(k), p.log.len() as int) && none_got(q.log, k + 1)) by {
        reveal(last_got);
    }
    (k, m)
}

proof fn lemma_of_kind_take(k: PacketKind, fs: Seq<SpecFrame>, f: int)
    requires
        0 <= f <= fs.len(),
    ensures
        of_kind(k, fs.take(f)) == of_kind(k, fs).take(of_kind(k, fs.take(f)).len() as int),
        0 <= of_kind(k, fs.take(f)).len() <= of_kind(k, fs).len(),
{
    assert(of_kind(k, fs.take(f)) =~= of_kind(k, fs).take(f));
}

/// A pump's history before its packet is cut at that packet.
#[verifier::spinoff_prover]
proof fn lemma_pump_at(p: SpecQuicServer, q: SpecQuicServer, k: int, m: LdRun, now: u64, new: SpecServer, old: SpecServer, c: ConnId)
    requires
        p == old.slots[c].q,
        q == new.slots[c].q,
        pump_there(old, now, new, c),
        last_got(p.log, q.log, k),
        log_ran(m, pump_ld(old, now, new, c), q.log.take(k), p.log.len(), clamped(now, p.h3s.conn.now)),
    ensures
        cut_at(m, q.h3s.conn.ld, q.log, p.log.len(), clamped(now, p.h3s.conn.now), k, pump_ld(old, now, new, c)),
{
    let t = clamped(now, p.h3s.conn.now);
    let z = pump_ld(old, now, new, c);
    assert(pump_history(old, now, new, c, z));
    let (k2, f, m2, v) = choose|k2: int, f: int, m2: LdRun, v: SpecQuicServer|
        last_got(p.log, q.log, k2) && q.log[k2]->Got_seen <= k2 && #[trigger] fed_cut(p, q, k2, f, m2, z, v, t);
    assert(k2 == k && p.log.len() <= k < q.log.len() && q.log[k] is Got && none_got(q.log, k + 1)) by {
        reveal(last_got);
    }
    let g = q.log[k]->Got_p;
    let b = q.log.take(k);
    assert(b.take(q.log[k]->Got_seen as int) =~= q.log.take(q.log[k]->Got_seen as int));
    lemma_of_kind_take(g.kind, g.frames, f);
    let xs = of_kind(g.kind, g.frames);
    let n = of_kind(g.kind, g.frames.take(f)).len() as int;
    assert(ld_frames(z, q.h3s.conn.ld, xs.take(n), t, ack_tp_in(b.take(q.log[k]->Got_seen as int))));
    assert(ld_upto(z, q.h3s.conn.ld, xs, t, ack_tp_in(b.take(q.log[k]->Got_seen as int)))) by {
        reveal(ld_upto);
    }
    assert(entry_cut(z, q.h3s.conn.ld, b, q.log[k], t));
}

/// The acts of a log's entries up to `jc` come first among the acts of all of them and what HTTP/3 then said (`ss`), and no packet is opened
/// behind them (split off `lemma_cut_said` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_cut_laid(log: Seq<TlsCall>, n: int, jc: int, at: int, rd: int, m: nat, ss: Seq<Act>)
    requires
        0 <= n <= jc <= log.len(),
        jc < log.len() ==> none_got(log, jc + 1),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
    ensures
        log_acts(log, n, jc, at, rd, m).is_prefix_of(log_acts(log, n, log.len() as int, at, rd, m) + ss),
        none_opened(log_acts(log, n, log.len() as int, at, rd, m) + ss, log_acts(log, n, jc, at, rd, m).len() as int),
{
    let (zs, ys) = (log_acts(log, n, jc, at, rd, m), log_acts(log, n, log.len() as int, at, rd, m));
    let xs = ys + ss;
    lemma_acts_front(log, n, jc, log.len() as int, at, rd, m);
    lemma_acts_behind(log, n, jc, log.len() as int, at, rd, m);
    assert(none_opened(xs, zs.len() as int)) by {
        reveal(none_opened);
        assert forall|v: int| zs.len() < v < xs.len() implies !((#[trigger] xs[v]) is Opened) by {
            if v < ys.len() {
                assert(xs[v] == ys[v]);
            } else {
                assert(xs[v] == ss[v - ys.len()]);
                assert(is_said(ss[v - ys.len()]));
            }
        }
    }
    assert(zs =~= xs.take(zs.len() as int));
}

/// The acts of those entries are the first the datagram did, and at home.
#[verifier::spinoff_prover]
proof fn lemma_cut_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr, jc: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let c = leader(led_of(run, units, i + 1).0, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            &&& shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
            &&& old.slots[c].q.log.len() <= jc <= new.slots[c].q.log.len()
            &&& jc < new.slots[c].q.log.len() ==> none_got(new.slots[c].q.log, jc + 1)
        }),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (at, rd) = (old.hist.len() as int, draw_ix(old.hist));
            let n = w.ls[j].acts.len() as int;
            let zs = log_acts(q.log, p.log.len() as int, jc, at, rd, n as nat);
            &&& j < w.ls.len()
            &&& zs.is_prefix_of(w2.ls[j].acts.skip(n))
            &&& none_opened(w2.ls[j].acts.skip(n), zs.len() as int)
            &&& homebody(h, zs, x)
            &&& forall|k: int| p.log.len() <= k < jc && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    assert(unit_ok(old, u, new) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(hears(old, u, new, c)) by {
        reveal(hears);
    }
    assert(w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c] && w.who[c] == j);
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let (at, rd) = (old.hist.len() as int, draw_ix(old.hist));
    let n = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(n);
    let ys = heard_more(w.ls[j], p.log, q.log, at, rd);
    assert(xs == ys + ss);
    let n0 = p.log.len();
    let zs = log_acts(q.log, n0 as int, jc, at, rd, n as nat);
    lemma_cut_laid(q.log, n0 as int, jc, at, rd, n as nat, ss);
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    assert(n <= w2.ls[j].acts.len()) by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_front_home(h, w2.ls[j].acts, n, zs, x);
    lemma_cut_said_quiet(h, old, u, new, w, w2, j, x, jc);
}

/// The first of the acts a unit added are at home, as all of the life's are.
#[verifier::spinoff_prover]
proof fn lemma_front_home(h: Seq<Ev>, a: Seq<Act>, n: int, zs: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        0 <= n <= a.len(),
        zs.is_prefix_of(a.skip(n)),
    ensures
        homebody(h, zs, x),
{
    lemma_home_skip(h, a, n, x);
    reveal(homebody);
    let xs = a.skip(n);
    assert forall|v: int| 0 <= v < zs.len() implies home_act(h, #[trigger] zs[v], x) by {
        assert(zs[v] == xs[v]);
    }
}

/// No packet in front of the ending one answers a challenge.
#[verifier::spinoff_prover]
proof fn lemma_cut_said_quiet(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr, jc: int)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        crate::ending_heard::cuts_here(old, u, new, w2, j),
        u is Datagram,
        stayed(h, w2, j, x),
        jc <= new.slots[leader(w2, j)].q.log.len(),
    ensures
        ({
            let c = leader(w2, j);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            forall|k: int| p.log.len() <= k < jc && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames)
        }),
{
    let c = leader(w2, j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert forall|k: int| p.log.len() <= k < jc && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        lemma_cut_entry_quiet(h, old, u, new, w, w2, j, x, k);
    }
}



/// The front of the datagram woven, from what the view before and the log say.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_front_all(g: Rx, e: LdRun, r: LdRun, log: Seq<TlsCall>, srv: tls::api_spec::SpecTls, j: int)
    requires
        cut_at(g.m, r, log, g.n0, g.now, j, g.r),
        g.m == e || calm(e, g.m) && lossless(g.m, e.steps.len() as int),
        ld_ok(r),
        homed(r, 0),
        unreset(e),
        g.o == e.steps.len() && g.log == log.take(j) && g.p == 0 && g.n0 <= j <= log.len(),
        one_addr(g.addrs, 0, g.x),
        forall|k: int| g.n0 <= k < j && (#[trigger] log[k]) is Got ==> no_reply(log[k]->Got_p.frames),
        forall|k: int| g.n0 <= k < j && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(g.h, g.rd),
        homebody(g.h, log_acts(log, g.n0 as int, j, g.at, g.rd, g.cnt), g.x),
        acts_ok(g.cfg.chains, g.l.tp, log),
        ran_ok(log, srv),
        srv.cfg == g.cfg.chains && srv.tp == g.l.tp,
        sync(g.h, g.cfg, g.l, g.b, e.now_state(), 0, g.x),
        g.b.len() > 0 && (g.b[0] is Opened || g.b[0] is Refused),
        time_of(g.h, g.b) == g.now,
        e.now_state().clock <= g.now,
        given_too(g.h, g.cfg, g.l, g.b, e.now_state()),
        all_judged(g.h, g.b),
        agrees(g.b, e, e.steps.len() as int),
        tied(sents(g.r.steps), flights(g.h, g.b), g.addrs),
        apart_all(pkts(g.h, g.b)),
        homebody(g.h, g.b, g.x),
        tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, log.take(g.n0 as int)),
        sents(g.r.steps) == sents(e.steps),
        sents(g.r.steps.take(e.steps.len() as int)) == sents(g.r.steps),
    ensures
        ({
            let zs = log_acts(log, g.n0 as int, j, g.at, g.rd, g.cnt);
            let a = woven(g.r, g.addrs, false, g.o, g.b, zs);
            &&& sync(g.h, g.cfg, g.l, a, g.r.now_state(), 0, g.x)
            &&& all_judged(g.h, a)
            &&& pkts(g.h, a) == pkts(g.h, g.b)
            &&& homebody(g.h, a, g.x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& stop(g.r, false, g.o, zs, zs.len() as int) == g.r.steps.len()
            &&& g.o <= g.r.steps.len()
        }),
{
    lemma_slot_zero();
    lemma_front_runs(g, e, r, log, srv, j);
    lemma_front_begun(g, e, log, j);
    lemma_front_says(g);
    reveal(Rx::rx_runs);
}

/// The datagram is from the client's address.
proof fn lemma_cut_from_here(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        crate::ending_heard::cuts_here(old, u, new, w2, j),
        stayed(h, w2, j, x),
        ({
            let c = leader(w2, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
        }),
        u is Datagram,
    ensures
        u->Datagram_from == x,
{
    let c = leader(w2, j);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let n = old.hist.len() as int;
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(unit_ok(old, u, new) && world_ok(old, w) && grows(w.ls, w2.ls) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    assert(old.slots.dom().contains(c));
    assert(w.who.contains_key(c) && w.who[c] == j) by {
        reveal(unit_at);
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }));
    reveal(stayed);
    lemma_moved(old, u, new, w);
    reveal(moved_next);
    assert(new.hist[n] == h[n]);
    assert(w2.owner.contains_key(n) && w2.owner[n] == j);
}

/// The front of the life that a datagram ended, ruled and settled, and the rest of what the datagram did after it as it is: acts that
/// only quit.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_done(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (r: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let (o, addrs) = (run[i].slots[c].q.h3s.conn.ld.steps.len() as int, run[i + 1].slots[c].addrs);
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let (zs, us) = r;
            let a = woven(z, addrs, false, o, b, zs);
            &&& j < w.ls.len() && xs == zs + us
            &&& woven(z, addrs, false, o, b, xs) == put_all(a, us)
            &&& whole_of(run, units, i + 1)[j] == put_all(a, us)
            &&& all_right(h, cfg, ls[j], a)
            &&& all_settled(h, cfg, ls[j], a)
            &&& settled(h, cfg, ls[j], a)
            &&& forall|v: int| 0 <= v < us.len() ==> quit_act(#[trigger] us[v]) && !is_rec(us[v])
            &&& forall|v: int| 0 < v < us.len() ==> !((#[trigger] us[v]) is Opened)
        }),
{
    hide(server_ok_run);
    let k = i + 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let zs = lemma_cut_split(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    let z = weave_ld(old, u, new, c);
    let (o, addrs, b, l) = (old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].addrs, fs[j], ls[j]);
    let n = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(n);
    let us = xs.skip(zs.len() as int);
    assert(xs =~= zs + us);
    lemma_plain_upto(h, cfg, run, units, k);
    crate::fits_run::lemma_unit_unsent(h, cfg, run, units, i, j, n);
    assert(life_grows(w.ls[j], w2.ls[j])) by {
        reveal(unit_at);
    }
    assert forall|v: int| 0 <= v < us.len() implies quit_act(#[trigger] us[v]) && !is_rec(us[v]) by {
        assert(us[v] == xs[zs.len() + v]);
        assert(us[v] == w2.ls[j].acts[n + zs.len() + v]);
        assert(!(xs[zs.len() + v] is Sent));
        reveal(all_plain);
        reveal(plain_acts);
        assert(plain_acts(w2.ls[j].acts));
    }
    assert forall|v: int| 0 < v < us.len() implies !((#[trigger] us[v]) is Opened) by {
        reveal(none_opened);
        assert(us[v] == xs[zs.len() + v]);
    }
    lemma_heard_shut(z, addrs, o, b, zs, us);
    let a = woven(z, addrs, false, o, b, zs);
    let full = whole_of(run, units, k)[j];
    assert(full == put_all(a, us));
    lemma_put_all_at(a, us);
    lemma_cut_front(h, cfg, ls, run, units, i, j, x, a);
    (zs, us)
}

/// The clause of the life that a datagram ended.
#[verifier::spinoff_prover]
proof fn lemma_cut_right(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        all_right(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (zs, us) = lemma_cut_done(h, cfg, ls, run, units, i, j, x);
    let c = leader(led_of(run, units, i + 1).0, j);
    let z = weave_ld(run[i], units[i], run[i + 1], c);
    let (o, addrs) = (run[i].slots[c].q.h3s.conn.ld.steps.len() as int, run[i + 1].slots[c].addrs);
    lemma_right_quits(h, cfg, ls[j], woven(z, addrs, false, o, whole_of(run, units, i)[j], zs), us);
}

/// The front, `a`, of the life that a datagram ended, ruled: the clause of it.
#[verifier::spinoff_prover]
proof fn lemma_cut_front(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        j < led_of(run, units, i).0.ls.len(),
        a.len() <= whole_of(run, units, i + 1)[j].len(),
        whole_of(run, units, i + 1)[j].take(a.len() as int) == a,
        pkts(h, a) == pkts(h, whole_of(run, units, i)[j]),
        homebody(h, a, x),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        rulings(h, cfg, ls[j], x, a),
        all_judged(h, a),
    ensures
        all_right(h, cfg, ls[j], a),
        all_settled(h, cfg, ls[j], a),
        settled(h, cfg, ls[j], a),
{
    hide(server_ok_run);
    let k = i + 1;
    let (old, new) = (run[i], run[k]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let (b, l) = (fs[j], ls[j]);
    let full = whole_of(run, units, k)[j];
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_viewed(h, cfg, ls, run, units, i, c, x);
    let s = old.slots[c];
    assert(apart_all(pkts(h, b)) && all_to(h, b, x)) by {
        reveal(crate::home_pto::seen_all);
        let e = s.q.h3s.conn.ld;
        lemma_stands_pkts(h, b, e, e.steps.len() as int, s.addrs, 0, x);
        reveal(crate::home_ack::stands);
    }
    assert(crate::settling::all_to(h, a, x)) by {
        assert(crate::settling::all_to(h, b, x));
    }
    lemma_cut_live(h, cfg, ls, run, units, i, j);
    assert(opened_live(h, cfg, l, a)) by {
        reveal(opened_live);
        assert forall|v: int| 0 <= v < a.len() && (#[trigger] a[v]) is Opened implies !discarded(h, cfg, l, a.take(v), a[v]->Opened_p.kind) by {
            assert(a[v] == full.take(a.len() as int)[v]);
            assert(full[v] is Opened);
            assert(a.take(v) =~= full.take(v));
        }
    }
    lemma_rulings_say(h, cfg, l, x, a);
    lemma_due_upto(h, cfg, ls, run, units, k, j, x);
    lemma_lasting_upto(h, cfg, ls, run, units, k, j, x);
    assert(all_due(h, cfg, l, a)) by {
        reveal(all_due);
        assert forall|v: int| 0 <= v < a.len() implies a.take(v) == full.take(v) && #[trigger] a[v] == full[v] by {
            assert(a[v] == full.take(a.len() as int)[v]);
            assert(a.take(v) =~= full.take(v));
        }
    }
    assert(all_lasting(h, cfg, l, a)) by {
        reveal(all_lasting);
        assert forall|v: int| 0 <= v < a.len() implies a.take(v) == full.take(v) && #[trigger] a[v] == full[v] by {
            assert(a[v] == full.take(a.len() as int)[v]);
            assert(a.take(v) =~= full.take(v));
        }
    }
    lemma_right_settled(h, cfg, l, a);
}

/// The packets of the life after the unit were opened under keys held.
#[verifier::spinoff_prover]
proof fn lemma_cut_live(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        opened_live(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let k = i + 1;
    let (new, w2, fs) = (run[k], led_of(run, units, k).0, whole_of(run, units, k));
    let c = leader(w2, j);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, run[i], units[i], new, led_of(run, units, i).0, w2, whole_of(run, units, i), j);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let (m, q) = (w2.ls[j], new.slots[c].q);
    assert(slot_told(new.hist, new.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(initials_early(got_pkts(q.log))) by {
        reveal(crate::why_run::all_led);
    }
    assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    crate::heard_step::lemma_told_idle(new.hist, h, cfg.chains, m, m, q.log);
    crate::live_rx::lemma_told_live(h, cfg, m, q.log);
    assert(strip(fs[j]) == strip(m.acts)) by {
        reveal(wholes);
    }
    assert(m.tp == ls[j].tp);
    crate::live_rx::lemma_blind_live(h, cfg, ls[j], m, fs[j]);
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
    } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
        lemma_cut_right(h, cfg, ls, run, units, i, j, x);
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

/// ... its client having stayed.
#[verifier::spinoff_prover]
proof fn lemma_rests_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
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
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        rests(h, cfg, whole(run, units, ls)[j]),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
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
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    lemma_rests_given(h, cfg, run, units, ls, j, x);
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
        one_clock(h),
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
        one_clock(h),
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

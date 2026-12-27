//! Over a run: each open connection's challenges out and paths proved are those of its acts (`waited::conn_waited`; RFC 9000 §8.2.3, §8.2.4).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::answered::*;
use crate::exact::*;
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::pathed::*;
use crate::roads::*;
use crate::sent_on::{lemma_tx_acts, tx_facts};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frames, tr};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// The connection that sends
// =====================================================================================================================

/// Datagram `y` of the turn is an act that the turn put into the whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_place(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, y: int) -> (n: int)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot),
        fs[w.who[u->Transmit_slot]].is_prefix_of(whole_next(old, u, new, w, w2, fs)[w.who[u->Transmit_slot]]),
        0 <= y < new.hist.len() - old.hist.len(),
    ensures
        ({
            let c = u->Transmit_slot;
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            let l = new.slots[c].q.h3s.conn.v_out_log();
            &&& b.len() <= n < g.len()
            &&& g[n] matches Act::Sent { at, ps, .. } && at == old.hist.len() + y && ps == l[old.slots[c].q.h3s.conn.v_out_log().len() + y].packets
        }),
{
    let c = u->Transmit_slot;
    let j = w.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    let (b, g) = (fs[j], gs[j]);
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w)) && wholes(w.ls, fs) && wholes(w2.ls, gs)) by {
        reveal(road_facts);
    }
    lemma_tx_acts(old, u, new, w, w2, h);
    let (a, z) = (w.ls[j].acts, w2.ls[j].acts);
    assert(z.skip(a.len() as int) == sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(
        old,
        c,
        u->Transmit_now,
        new,
    )) && 0 <= j < w.ls.len() && w2.ls.len() == w.ls.len()) by {
        reveal(tx_facts);
    }
    assert(a.is_prefix_of(z)) by {
        reveal(unit_at);
        reveal(grows);
        assert(w.ls[j].acts.is_prefix_of(w2.ls[j].acts));
    }
    assert(strip(b) == strip(a) && strip(g) == strip(z)) by {
        reveal(wholes);
    }
    let i = a.len() + y;
    let t = z.skip(a.len() as int);
    assert(t.len() == new.hist.len() - old.hist.len() && t.len() == z.len() - a.len());
    assert(t[y] == z[i]);
    let n = lemma_place(g, z, i);
    assert(z.take(a.len() as int) =~= a);
    lemma_strip_take(z, a.len() as int, i);
    if n < b.len() {
        assert(g.take(b.len() as int) =~= b);
        lemma_strip_take(g, n, b.len() as int);
    }
    n
}

/// What the turn's datagrams leave out.
#[verifier::spinoff_prover]
proof fn lemma_tx_waits(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, p: PathId, d: [u8; 8])
    requires
        wait_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot) && w2.who.contains_key(u->Transmit_slot),
        new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open,
        conn_waited(h, old.slots[u->Transmit_slot].q.h3s.conn, old.slots[u->Transmit_slot].addrs, fs[w.who[u->Transmit_slot]]),
        asked_out(new.slots[u->Transmit_slot].q.h3s.conn, p, d),
    ensures
        new.slots[u->Transmit_slot].addrs.contains_key(p),
        waiting(h, whole_next(old, u, new, w, w2, fs)[w.who[u->Transmit_slot]], d@, new.slots[u->Transmit_slot].addrs[p]),
{
    hide(out_at);
    let c = u->Transmit_slot;
    let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let m = old.slots[c].addrs;
    assert(road_facts(h, old, u, new, w, w2, fs)) by {
        reveal(wait_facts);
    }
    assert(unit_ok(old, u, new) && new.hist.is_prefix_of(h) && w.who.dom().contains(c) && world_ok(old, w)) by {
        reveal(road_facts);
        reveal(unit_at);
    }
    lemma_new_said(h, old, u, new, w, w2, fs, c);
    lemma_lapses_none(old, u, new, c);
    lemma_slot_addrs(old, u, new, c);
    assert forall|n: int| b.len() <= n < g.len() implies !((#[trigger] g[n]) is Opened) && !(g[n] is Dropped) && (g[n] matches Act::Lapsed { of } ==> of
        == ISet::<Addr>::empty()) by {
        reveal(new_said);
        reveal(hears);
    }
    assert(sent_ok(old, c, u->Transmit_now, new));
    let paths = lemma_sends_asked(old, c, u->Transmit_now, new);
    reveal(asked_since);
    if asked_out(x, p, d) {
        assert(m.contains_key(p) && waiting(h, b, d@, m[p])) by {
            reveal(conn_waited);
        }
        lemma_waiting_more(h, b, g, d@, m[p]);
    } else {
        let e = choose|e: int| 0 <= e < new.hist.len() - old.hist.len() && #[trigger] went_asking(old.slots[c], y.v_out_log(), paths, e, p, d);
        assert(sent_asked(old, c, new, paths, e));
        let n = lemma_sent_place(h, old, u, new, w, w2, fs, e);
        let at = old.hist.len() + e;
        assert(h[at] == new.hist[at]);
        let dg = y.v_out_log()[x.v_out_log().len() + e];
        assert(dg.packets[0].frames.contains(SpecFrame::PathChallenge(d@)));
        assert(asks_at(h, g, n, d@, m[p]));
        assert(out_at(h, g, n, d@, m[p])) by {
            reveal(out_at);
        }
        reveal(waiting);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_waited_tx(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        wait_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot) && w2.who.contains_key(u->Transmit_slot),
        new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open,
        conn_waited(h, old.slots[u->Transmit_slot].q.h3s.conn, old.slots[u->Transmit_slot].addrs, fs[w.who[u->Transmit_slot]]),
    ensures
        conn_waited(h, new.slots[u->Transmit_slot].q.h3s.conn, new.slots[u->Transmit_slot].addrs, whole_next(old, u, new, w, w2, fs)[w.who[u->Transmit_slot]]),
{
    let c = u->Transmit_slot;
    let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (m, m2) = (old.slots[c].addrs, new.slots[c].addrs);
    assert(road_facts(h, old, u, new, w, w2, fs)) by {
        reveal(wait_facts);
    }
    assert(unit_ok(old, u, new) && w.who.dom().contains(c) && world_ok(old, w)) by {
        reveal(road_facts);
        reveal(unit_at);
    }
    lemma_new_said(h, old, u, new, w, w2, fs, c);
    lemma_slot_addrs(old, u, new, c);
    assert(sent_ok(old, c, u->Transmit_now, new));
    let paths = lemma_sends_asked(old, c, u->Transmit_now, new);
    assert forall|p: PathId| #[trigger] has_answer(tr(y.paths.paths, p)) implies m2.contains_key(p) && proven(h, g, m2[p]) by {
        assert(has_answer(tr(x.paths.paths, p))) by {
            reveal(asked_since);
        }
        assert(m.contains_key(p) && proven(h, b, m[p])) by {
            reveal(conn_waited);
        }
        lemma_proven_more(h, b, g, m[p]);
    }
    assert forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(y, p, d) implies m2.contains_key(p) && waiting(h, g, d@, m2[p]) by {
        lemma_tx_waits(h, old, u, new, w, w2, fs, p, d);
    }
    reveal(conn_waited);
}

// =====================================================================================================================
// A connection begun, and the run
// =====================================================================================================================

/// It waits for nothing, and nothing was answered.
#[verifier::spinoff_prover]
proof fn lemma_waited_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, f: Seq<Act>)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        law_of(new.slots[c].q),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        conn_waited(h, new.slots[c].q.h3s.conn, new.slots[c].addrs, f),
{
    let k = new.slots[c].q.h3s.conn;
    let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let c0 = lemma_feds_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    assert(asks_fed(c0, k)) by {
        reveal(conn_fed);
        reveal(echoes_fed);
    }
    assert forall|p: PathId, d: [u8; 8]| !#[trigger] asked_out(k, p, d) by {
        reveal(asks_fed);
        assert(!asked_out(c0, p, d));
    }
    assert forall|p: PathId| !#[trigger] has_answer(tr(k.paths.paths, p)) by {
        lemma_answer_born(c0, k, Some(0), d.len(), p);
    }
    reveal(conn_waited);
}

/// Each open connection's.
#[verifier::opaque]
pub open spec fn all_waited(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> conn_waited(h, s.slots[c].q.h3s.conn, s.slots[c].addrs, fs[w.who[c]])
}

#[verifier::spinoff_prover]
proof fn lemma_waited_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        wait_facts(h, old, u, new, w, w2, fs),
        all_waited(h, old, w, fs),
    ensures
        all_waited(h, new, w2, whole_next(old, u, new, w, w2, fs)),
{
    hide(lapses);
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(road_facts(h, old, u, new, w, w2, fs) && laws(new)) by {
        reveal(wait_facts);
    }
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(road_facts);
        reveal(unit_at);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies conn_waited(
        h,
        new.slots[c].q.h3s.conn,
        new.slots[c].addrs,
        gs[w2.who[c]],
    ) by {
        assert(new.slots.dom().contains(c));
        if w.who.contains_key(c) {
            assert(old.slots.dom().contains(c));
            lemma_new_said(h, old, u, new, w, w2, fs, c);
            if u is Transmit && u->Transmit_slot == c {
                assert(sent_ok(old, c, u->Transmit_now, new));
                assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
                    let p = lemma_sends_asked(old, c, u->Transmit_now, new);
                    reveal(asked_since);
                }
                assert(conn_waited(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, fs[w.who[c]])) by {
                    reveal(all_waited);
                }
                lemma_waited_tx(h, old, u, new, w, w2, fs);
            } else {
                let f = lemma_waited_fed(h, cfg, old, u, new, w, w2, fs, c);
                assert(f.x.v_phase_spec() is Open) by {
                    reveal(fed_told);
                }
                assert(conn_waited(h, f.x, f.m, f.b)) by {
                    reveal(all_waited);
                }
                lemma_fed_waited(h, f);
            }
        } else {
            assert(!old.slots.dom().contains(c));
            assert(law_of(new.slots[c].q)) by {
                reveal(laws);
            }
            lemma_waited_born(h, old, u, new, c, gs[w2.who[c]]);
        }
    }
    reveal(all_waited);
}

#[verifier::spinoff_prover]
pub proof fn lemma_wait_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        wait_facts(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_road_facts(h, cfg, run, units, i);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i + 1);
    crate::kept_paths::lemma_paths_kept(h, cfg, run, units, i);
    lemma_laws(h, cfg, run, units, i);
    lemma_laws(h, cfg, run, units, i + 1);
    reveal(wait_facts);
}

proof fn lemma_waited_none(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>)
    ensures
        all_waited(h, run[0], led_of(run, units, 0).0, whole_of(run, units, 0)),
{
    reveal(all_waited);
}

#[verifier::spinoff_prover]
proof fn lemma_waited_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        all_waited(h, run[i], led_of(run, units, i).0, whole_of(run, units, i)),
    ensures
        all_waited(h, run[i + 1], led_of(run, units, i + 1).0, whole_of(run, units, i + 1)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_wait_facts(h, cfg, run, units, i);
    lemma_waited_unit(h, cfg, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_all_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_waited(h, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    if k == 0 {
        lemma_waited_none(h, run, units);
    } else {
        lemma_all_waited(h, cfg, run, units, k - 1);
        lemma_waited_next(h, cfg, run, units, k - 1);
    }
}

} // verus!

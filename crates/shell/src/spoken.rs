//! C3 of the server's own lives (`master::crypto_said`): every CRYPTO frame a life sent is a piece of the messages TLS had answered with
//! at its packet's level. quictls ensures that the log's CRYPTO frames carry TLS's record (`v_tls_sent`, in `transmit_step`), and that
//! the record is the messages of the answers in its log (`record_ok`, in `ran_ok`); the life's TLS gave those answers (`ran::tls_at`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::h3_run::acts_before;
use crate::h3_run::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::crypto_log::{crypto_of, dgram_crypto, frame_of, log_crypto};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, ran_ok, tls_sent};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::v_tls_sent;
use quictls::api_spec::qs_view::SpecQuicServer;
use tls::flight::{Level, SpecTlsEvent};

verus! {

/// The two folds of TLS's messages are one.
pub proof fn lemma_messages(ev: Seq<SpecTlsEvent>, k: PacketKind)
    ensures
        tls_messages(ev, level_of(k)) == tls_sent(ev, k),
    decreases ev.len(),
{
    if ev.len() > 0 {
        lemma_messages(ev.drop_last(), k);
        assert(forall|l: Level| #![auto] quictls::glue::level_kind(l) == k <==> l == level_of(k));
    }
}

/// After a transmit unit that sent something, the connection's CRYPTO frames are its TLS's record.
#[verifier::spinoff_prover]
proof fn lemma_unit_spoke(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        sent_log(new.slots[c].q) != sent_log(old.slots[c].q),
    ensures
        v_tls_sent(new.slots[c].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    if chain[k + 1] == chain[k] {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k - 1));
        assert(transmit_step(chain[k - 1], now, chain[k], Some(paths[k - 1]), ev_data(new.hist[old.hist.len() + k - 1])));
    }
    reveal(transmit_step);
}

/// The frame `f` of packet `n` of the datagram `x` the connection logged.
#[verifier::spinoff_prover]
proof fn lemma_frame_spoke(q: SpecQuicServer, x: int, n: int, y: int)
    requires
        v_tls_sent(q),
        ran_ok(q.log, q.tls),
        0 <= x < sent_log(q).len(),
        0 <= n < sent_log(q)[x].len(),
        0 <= y < sent_log(q)[x][n].frames.len(),
    ensures
        crypto_piece(answers(q.log), sent_log(q)[x][n].kind, sent_log(q)[x][n].frames[y]),
{
    let d = q.h3s.conn.v_out_log()[x];
    let p = d.packets[n];
    assert(sent_log(q)[x] == d.packets);
    assert(dgram_crypto(d, quictls::api_spec::qs_view::tls_out_of(q.tls.wire, q.h3s.conn.v_tls_out().key)));
    assert(crypto_of(p.frames, p.kind, quictls::api_spec::qs_view::tls_out_of(q.tls.wire, q.h3s.conn.v_tls_out().key)));
    assert(frame_of(p.frames[y], p.kind, quictls::api_spec::qs_view::tls_out_of(q.tls.wire, q.h3s.conn.v_tls_out().key)));
    lemma_messages(answers(q.log), p.kind);
    reveal(ran_ok);
}

/// Acts that hand TLS nothing leave it where it was.
proof fn lemma_calm_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() <= b.len(),
        a =~= b.take(a.len() as int),
        forall|i: int| a.len() <= i < b.len() ==> #[trigger] b[i] is Sent,
    ensures
        tls(h, cfg, l, b) == tls(h, cfg, l, a),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(b =~= a);
    } else {
        let c = b.drop_last();
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < c.len() implies #[trigger] c[i] is Sent by {
            assert(c[i] == b[i]);
        }
        lemma_calm_tls(h, cfg, l, a, c);
        assert(b[b.len() - 1] is Sent);
    }
}

/// A transmit unit's acts are datagrams.
#[verifier::spinoff_prover]
proof fn lemma_only_sends(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World)
    requires
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
    ensures
        ({
            let (a, b) = (w.ls[w.who[c]].acts, acts_next(old, Unit::Transmit { slot: c, now }, new, w).ls[w.who[c]].acts);
            &&& a.len() <= b.len() && a =~= b.take(a.len() as int)
            &&& forall|i: int| a.len() <= i < b.len() ==> #[trigger] b[i] is Sent
        }),
{
    reveal(acts_next);
    reveal(moved_next);
    let l = w.ls[w.who[c]];
    let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, now, new));
    let b = more(l, xs).acts;
    assert(b == l.acts + xs);
    assert forall|i: int| l.acts.len() <= i < b.len() implies #[trigger] b[i] is Sent by {
        assert(b[i] == xs[i - l.acts.len()]);
    }
}

#[verifier::opaque]
pub open spec fn spoke_all(s: SpecServer, w: World) -> bool {
    forall|j: int| 0 <= j < w.ls.len() ==> crypto_said(s.hist, s.cfg, #[trigger] w.ls[j]) && draws_there(s.hist, w.ls[j])
}

/// The draws of the calls of TLS are events there are.
pub open spec fn draws_there(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tls { rand, .. } ==> 0 <= rand < h.len())
}

/// A datagram after the last act that TLS heard carries what the connection `q` logged as its `x`th.
#[verifier::spinoff_prover]
proof fn lemma_sent_spoke(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, n: int, q: SpecQuicServer, x: int)
    requires
        a.len() <= n < m.acts.len(),
        a =~= m.acts.take(a.len() as int),
        forall|i: int| a.len() <= i < m.acts.len() ==> #[trigger] m.acts[i] is Sent,
        tls(h, cfg, m, m.acts).1 == answers(q.log),
        ran_ok(q.log, q.tls),
        v_tls_sent(q),
        0 <= x < sent_log(q).len(),
        m.acts[n]->Sent_ps == sent_log(q)[x],
    ensures
        speaks_tls(h, cfg, m, m.acts.take(n), m.acts[n]),
{
    let b = m.acts.take(n);
    let ps = m.acts[n]->Sent_ps;
    assert(b.take(a.len() as int) =~= m.acts.take(a.len() as int));
    assert(m.acts.take(b.len() as int) =~= b);
    assert forall|i: int| a.len() <= i < b.len() implies #[trigger] b[i] is Sent by {
        assert(b[i] == m.acts[i]);
    }
    lemma_calm_tls(h, cfg, m, a, b);
    lemma_calm_tls(h, cfg, m, a, m.acts);
    assert forall|k: int, y: int| 0 <= k < ps.len() && 0 <= y < ps[k].frames.len() implies crypto_piece(
        tls(h, cfg, m, b).1, ps[k].kind, #[trigger] ps[k].frames[y]) by {
        lemma_frame_spoke(q, x, k, y);
    }
}

/// The datagrams a unit added to a life.
#[verifier::spinoff_prover]
proof fn lemma_new_spoke(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int)
    requires
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        new.cfg == old.cfg,
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Sent,
    ensures
        speaks_tls(new.hist, new.cfg, g.ls[j], g.ls[j].acts.take(n), g.ls[j].acts[n]),
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    let (c, x) = lemma_sent_by(old, u, new, w, g, j, n);
    lemma_world_facts(old, u, new, w, w2);
    reveal(filled_from);
    lemma_known_at(old, w, c);
    lemma_known_at(new, g, c);
    lemma_who_on(w, w2, c);
    lemma_only_sends(old, c, u->Transmit_now, new, w);
    let q = new.slots[c].q;
    let (l, a, m) = (w.ls[j], w.ls[j].acts, g.ls[j]);
    lemma_unit_spoke(old, c, u->Transmit_now, new);
    lemma_new_answers(new, m, q);
    lemma_sent_spoke(new.hist, new.cfg, m, a, n, q, x);
}

/// The TLS of a life gave the answers in its connection's log.
pub proof fn lemma_new_answers(s: SpecServer, l: Life, q: SpecQuicServer)
    requires
        known(s.hist, s.cfg, l, q),
    ensures
        tls(s.hist, s.cfg, l, l.acts).1 == answers(q.log),
        ran_ok(q.log, q.tls),
{
    reveal(known);
    crate::ran::lemma_tls_at(s.hist, s.cfg, l, q);
    reveal(crate::ran::tls_at);
}

/// The acts there were.
#[verifier::spinoff_prover]
proof fn lemma_old_spoke(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        crypto_said(h, cfg, l),
        draws_there(h, l),
        h.is_prefix_of(h2),
        life_grows(l, m),
        0 <= i < l.acts.len(),
    ensures
        speaks_tls(h2, cfg, m, m.acts.take(i), m.acts[i]),
{
    let a = l.acts.take(i);
    assert(l.acts =~= m.acts.take(l.acts.len() as int));
    assert(m.acts.take(i) =~= a && m.acts[i] == l.acts[i]);
    assert(speaks_tls(h, cfg, l, a, l.acts[i]));
    assert forall|k: int| 0 <= k < a.len() implies ((#[trigger] a[k]) matches Act::Tls { rand, .. } ==> 0 <= rand < h.len()) by {
        assert(a[k] == l.acts[k]);
    }
    lemma_tls_same(h, h2, cfg, l, m, a);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_spoke_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        spoke_all(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        reveal(spoke_all);
    } else {
        let i = k - 1;
        lemma_spoke_upto(h, cfg, run, units, i);
        lemma_step_spoke(h, cfg, run, units, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_spoke(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        spoke_all(run[i], led_of(run, units, i).0),
    ensures
        spoke_all(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, g) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_step(h, cfg, run, units, i);
    lemma_step_known(h, cfg, run, units, i);
    crate::compose::lemma_run_cfg(h, cfg, run, units, i);
    crate::compose::lemma_run_cfg(h, cfg, run, units, i + 1);
    lemma_h3_upto(h, cfg, run, units, i + 1);
    assert forall|j: int| 0 <= j < g.ls.len() implies crypto_said(new.hist, new.cfg, #[trigger] g.ls[j]) && draws_there(new.hist, g.ls[j]) by {
        assert forall|n: int| 0 <= n < g.ls[j].acts.len() implies speaks_tls(
            new.hist, new.cfg, g.ls[j], g.ls[j].acts.take(n), #[trigger] g.ls[j].acts[n]) by {
            if n < acts_before(w, j).len() {
                assert(life_grows(w.ls[j], g.ls[j]));
                assert(crypto_said(old.hist, old.cfg, w.ls[j]) && draws_there(old.hist, w.ls[j])) by { reveal(spoke_all) }
                lemma_old_spoke(old.hist, new.hist, cfg, w.ls[j], g.ls[j], n);
            } else if g.ls[j].acts[n] is Sent {
                lemma_new_spoke(old, u, new, w, g, j, n);
            }
        }
        lemma_came_all(h, cfg, run, units, i + 1, j);
    }
    reveal(spoke_all);
}

/// Every call of TLS of a life came with a turn's draw.
proof fn lemma_came_all(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        draws_there(run[k].hist, led_of(run, units, k).0.ls[j]),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    let l = w.ls[j];
    lemma_led_upto(h, cfg, run, units, k);
    reveal(all_came);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Tls { rand, .. } ==> 0 <= rand < s.hist.len()) by {
        assert(came(s.hist, s.cfg, l, l.acts.take(i), l.acts[i]));
    }
}

proof fn lemma_led_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() ==> all_came(run[k].hist, run[k].cfg, #[trigger] led_of(run, units, k).0.ls[j]),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(heard_ok(s, w)) by {
        reveal(led_at);
        reveal(sends_told);
    }
    reveal(heard_ok);
}

/// C1 of a life (`fed.rs`: `tls_heard` is `act_ok`'s clause).
pub proof fn lemma_lift_given(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        acts_heard(h, cfg, l),
    ensures
        crypto_given(h, cfg, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies gives_tls(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        if l.acts[i] is Tls {
            lemma_given_at(h, cfg, l, i);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_given_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        acts_heard(h, cfg, l),
        0 <= i < l.acts.len(),
        l.acts[i] is Tls,
    ensures
        gives_tls(h, cfg, l, l.acts.take(i), l.acts[i]),
{
    reveal(acts_heard);
}

/// C3 of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_crypto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        crypto_said(h, cfg, ls[j]),
{
    let n = units.len() as int;
    lemma_spoke_upto(h, cfg, run, units, n);
    crate::compose::lemma_run_cfg(h, cfg, run, units, n);
    crate::taken::lemma_prefix(h, cfg, run, units, n);
    assert(ls == led_of(run, units, n).0.ls) by { reveal(lives_are) }
    let (s, l) = (run[n], ls[j]);
    assert(crypto_said(s.hist, cfg, l) && draws_there(s.hist, l)) by { reveal(spoke_all) }
    assert(s.hist.is_prefix_of(h));
    assert(l.acts.take(l.acts.len() as int) =~= l.acts);
    assert(life_grows(l, l));
    assert forall|i: int| 0 <= i < l.acts.len() implies speaks_tls(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        lemma_old_spoke(s.hist, h, cfg, l, l, i);
    }
}

} // verus!

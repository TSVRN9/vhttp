//! A run cut at any view is a run (`lemma_cut`): of the history that view has, with the same lives there. So whatever is proved of the end
//! of a run, over its whole history, holds at every view over the history as it was then: at a wait, for one, where `master::life_ok`
//! judges the server by `h.take(at)`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::draws::*;
use crate::closes::closes_ok;
use crate::exact::*;
use crate::goaway::*;
use crate::reads::*;
use crate::resets::*;
use crate::said::*;
use crate::share::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::slots_held;
use crate::theorem::*;
use crate::woven::*;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::h3s_resets::{resets_final, resets_sized};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_answer;

verus! {

/// The first `n` units of a run.
pub open spec fn cut(run: Seq<SpecServer>, units: Seq<Unit>, n: int) -> (Seq<SpecServer>, Seq<Unit>) {
    (run.take(n + 1), units.take(n))
}

proof fn lemma_cut_draws(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        draws_once(run, units),
    ensures
        draws_once(run.take(n + 1), units.take(n)),
{
    reveal(taken);
    let b = choose|b: int| taken(run, units, b);
    let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
    assert(taken_by(run.take(n + 1), units.take(n), ks.take(n), b));
    assert(taken(run.take(n + 1), units.take(n), b));
}

#[verifier::spinoff_prover]
proof fn lemma_cut_ok(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= n <= units.len(),
    ensures
        run_ok(run[n].hist, cfg, run.take(n + 1), units.take(n)),
{
    hide(unit_ok);
    hide(unit_turn);
    hide(draws_once);
    lemma_cut_draws(run, units, n);
    crate::told_token::lemma_follows_take(run, units, n);
    let (r, u) = cut(run, units, n);
    assert forall|i: int| 0 <= i < u.len() implies unit_turn(r[i], #[trigger] u[i]) by {
        assert(u[i] == units[i]);
    }
    assert forall|i: int| 0 <= i < u.len() implies crate::wake::worked_run(r[i], #[trigger] u[i], r[i + 1]) by {
        assert(u[i] == units[i] && r[i] == run[i] && r[i + 1] == run[i + 1]);
    }
    assert forall|i: int| 0 <= i < u.len() implies unit_ok(r[i], #[trigger] u[i], r[i + 1]) by {
        assert(u[i] == units[i]);
    }
    assert forall|i: int| 0 <= i < u.len() implies (#[trigger] r[i + 1]).hist.take(r[i].hist.len() as int) == r[i].hist && r[i].hist.len()
        <= r[i + 1].hist.len() by {
        assert(r[i + 1] == run[i + 1]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_views(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        route_ok(run, units),
        admission_ok(run, units),
        requests_ok(run),
        answers_ok(run),
        wire_ok(run, units),
        resets_sent(run),
    ensures
        route_ok(run.take(n + 1), units.take(n)),
        admission_ok(run.take(n + 1), units.take(n)),
        requests_ok(run.take(n + 1)),
        answers_ok(run.take(n + 1)),
        wire_ok(run.take(n + 1), units.take(n)),
        resets_sent(run.take(n + 1)),
{
    hide(sends_said);
    hide(dispatch_ok);
    let (r, u) = cut(run, units, n);
    assert(route_ok(r, u)) by {
        reveal(route_ok);
        assert forall|i: int| #![trigger u[i]] 0 <= i < u.len() implies (u[i] matches Unit::Datagram { d, from, now, rnd } ==> dispatch_ok(
            r[i], d, from, now, rnd, r[i + 1])) by {
            assert(u[i] == units[i]);
        }
    }
    assert(admission_ok(r, u)) by {
        reveal(admission_ok);
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] admitted_ok(r[i], r[i + 1]) by {
            assert(admitted_ok(run[i], run[i + 1]));
        }
    }
    assert(requests_ok(r)) by {
        reveal(requests_ok);
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] crate::theorem::slots_held(r[i]) by {
            assert(crate::theorem::slots_held(run[i]));
        }
    }
    assert(answers_ok(r)) by {
        reveal(answers_ok);
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] slots_answered(r[i]) by {
            assert(slots_answered(run[i]));
        }
    }
    assert(wire_ok(r, u)) by {
        reveal(wire_ok);
        assert forall|i: int| #![trigger u[i]] 0 <= i < u.len() implies (u[i] matches Unit::Transmit { slot, now } ==> sends_said(
            r[i], slot, now, r[i + 1])) by {
            assert(u[i] == units[i]);
        }
    }
    assert(resets_sent(r)) by {
        reveal(resets_sent);
        assert forall|i: int, c: ConnId| 0 <= i < r.len() && #[trigger] r[i].slots.contains_key(c) implies resets_final(
            r[i].slots[c].q.h3s.conn.v_out_log()) && resets_sized(r[i].slots[c].q.h3s.conn.v_out_log()) by {
            assert(run[i].slots.contains_key(c));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_conns(run: Seq<SpecServer>, n: int)
    requires
        0 <= n < run.len(),
        forall|c: ConnId| #[trigger] conn_ok(run, c),
        goaways_ok(run),
        crate::phases::keys_ok(run),
    ensures
        forall|c: ConnId| #[trigger] conn_ok(run.take(n + 1), c),
        goaways_ok(run.take(n + 1)),
        crate::phases::keys_ok(run.take(n + 1)),
{
    hide(conn_moved);
    let r = run.take(n + 1);
    assert forall|c: ConnId| #[trigger] conn_ok(r, c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert forall|i: int|
            #![trigger r[i].slots.contains_key(c), r[i + 1]]
            0 <= i < r.len() - 1 && r[i].slots.contains_key(c) && r[i + 1].slots.contains_key(c) implies conn_moved(
            cert_names(r[i].cfg), r[i].slots[c].q, r[i + 1].slots[c].q) by {
            assert(run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c));
        }
    }
    assert(goaways_ok(r)) by {
        reveal(goaways_ok);
        assert forall|i: int| 0 <= i < r.len() implies slots_past(#[trigger] r[i]) by {
            assert(slots_past(run[i]));
        }
        assert forall|c: ConnId, i: int, j: int| 0 <= i <= j < r.len() && #[trigger] slot_through(r, c, i, j) implies accepted_past(
            r[i].slots[c].q.h3s,
            r[j].slots[c].q.h3s,
        ) by {
            assert forall|k: int| i <= k <= j implies (#[trigger] run[k]).slots.contains_key(c) by {
                assert(r[k].slots.contains_key(c));
            }
            assert(slot_through(run, c, i, j));
        }
        assert forall|c: ConnId, i: int, j: int| 0 <= i <= j < r.len() && #[trigger] slot_through(r, c, i, j) && !r[i].stop implies past_read(
            r[i].slots[c].q.h3s, r[j].slots[c].q.h3s) by {
            assert forall|k: int| i <= k <= j implies (#[trigger] run[k]).slots.contains_key(c) by {
                assert(r[k].slots.contains_key(c));
            }
            assert(slot_through(run, c, i, j));
        }
    }
    assert(crate::phases::keys_ok(r)) by {
        reveal(crate::phases::keys_ok);
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] crate::phases::slots_installed(r[i]) by {
            assert(crate::phases::slots_installed(run[i]));
        }
        assert forall|i: int| #![trigger r[i], r[i + 1]] 0 <= i < r.len() - 1 implies crate::phases::slots_grown(r[i], r[i + 1]) by {
            assert(run[i] == r[i] && run[i + 1] == r[i + 1]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_shakes(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        handshakes_ok(run, units),
    ensures
        handshakes_ok(run.take(n + 1), units.take(n)),
{
    hide(hs_ended);
    hide(slots_at);
    let (r, u) = cut(run, units, n);
    reveal(handshakes_ok);
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] slots_at(r[i]) by {
        assert(slots_at(run[i]));
    }
    assert forall|i: int| #![trigger u[i]] 0 <= i < u.len() implies (u[i] matches Unit::Timer { now, rnd } ==> hs_ended(
        r[i], now, rnd, r[i + 1])) by {
        assert(u[i] == units[i]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_resets(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        resets_known(run, units),
    ensures
        resets_known(run.take(n + 1), units.take(n)),
{
    hide(issued_tail);
    hide(bits_drawn);
    hide(rfc_reset_answer);
    let (r, u) = cut(run, units, n);
    reveal(resets_known);
    assert forall|i: int, j: int, c: ConnId, k: int|
        #![trigger r[i].slots.contains_key(c), reset_unit(r, u, j, k)]
        0 <= i <= j < u.len() && r[i].slots.contains_key(c) implies (reset_unit(r, u, j, k) matches Some((d, a)) ==> issued_tail(
        r[i].slots[c].q, d, a, k)) by {
        assert(run[i].slots.contains_key(c));
        assert(reset_unit(run, units, j, k) == reset_unit(r, u, j, k));
    }
    assert forall|i: int, c: ConnId| 0 <= i < r.len() && #[trigger] r[i].slots.contains_key(c) implies tokens_sent(
        r[i].slots[c].q, r[i].cfg.reset_key) by {
        assert(run[i].slots.contains_key(c));
    }
    assert forall|j: int| #![trigger u[j]] 0 <= j < u.len() implies (u[j] matches Unit::Datagram { rnd, .. } ==> bits_drawn(r[j].hist, rnd)) by {
        assert(u[j] == units[j]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_closes(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        closes_ok(run, units),
    ensures
        closes_ok(run.take(n + 1), units.take(n)),
{
    let (r, u) = cut(run, units, n);
    reveal(closes_ok);
    assert forall|i: int, c: ConnId| 0 <= i < u.len() implies #[trigger] crate::closes::close_kept(r[i], r[i + 1], c) by {
        assert(crate::closes::close_kept(run[i], run[i + 1], c));
    }
    assert forall|i: int, c: ConnId| 0 <= i < u.len() implies #[trigger] crate::closes::shown_kept(r[i], r[i + 1], c) by {
        assert(crate::closes::shown_kept(run[i], run[i + 1], c));
    }
    assert forall|i: int| 0 <= i < u.len() implies crate::closes::unit_closes(r[i], #[trigger] u[i], r[i + 1]) by {
        assert(u[i] == units[i]);
    }
    assert forall|i: int| 0 <= i < u.len() implies crate::closed_why::closes_said(r[i], #[trigger] u[i], r[i + 1]) by {
        assert(u[i] == units[i]);
    }
}

proof fn lemma_cut_took(run: Seq<SpecServer>, c: ConnId, gs: Seq<Seq<SpecFrame>>, n: int, k: nat)
    requires
        0 <= k <= n < run.len(),
        n <= gs.len(),
    ensures
        took_since(run.take(n + 1), c, gs.take(n), k) == took_since(run, c, gs, k),
    decreases k,
{
    if k > 0 {
        lemma_cut_took(run, c, gs, n, (k - 1) as nat);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_reads(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        reads_ok(run, units),
    ensures
        reads_ok(run.take(n + 1), units.take(n)),
{
    hide(unit_took);
    reveal(reads_ok);
    let (r, u) = cut(run, units, n);
    assert forall|c: ConnId| #[trigger] conn_reads(r, u, c) by {
        assert(conn_reads(run, units, c));
        let gs = choose|gs: Seq<Seq<SpecFrame>>| #[trigger] reads_with(run, units, c, gs);
        let fs = gs.take(n);
        assert(took_run(r, u, c, fs)) by {
            assert forall|i: int| #![trigger fs[i]] 0 <= i < u.len() implies fs[i] == gs[i] && u[i] == units[i] && r[i] == run[i] && r[i + 1] == run[i + 1] by {}
        }
        assert forall|k: int| 0 <= k < r.len() implies #[trigger] slot_reads(r, c, fs, k) by {
            assert(slot_reads(run, c, gs, k));
            lemma_cut_took(run, c, gs, n, k as nat);
        }
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] slot_keeps(r, c, i) by {
            assert(slot_keeps(run, c, i));
        }
        assert(reads_with(r, u, c, fs));
    }
}

proof fn lemma_cut_unproven(run: Seq<SpecServer>, units: Seq<Unit>, n: int, i: int)
    requires
        run.len() == units.len() + 1,
        0 <= i <= n <= units.len(),
    ensures
        unproven(run.take(n + 1), units.take(n), i) == unproven(run, units, i),
    decreases i,
{
    if i > 0 {
        lemma_cut_unproven(run, units, n, i - 1);
        assert(unproven(run.take(n + 1), units.take(n), i) =~= unproven(run, units, i));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_share(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        share_ok(run, units),
    ensures
        share_ok(run.take(n + 1), units.take(n)),
{
    reveal(share_ok);
    let (r, u) = cut(run, units, n);
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] share_at(r, u, i) by {
        assert(share_at(run, units, i));
        lemma_cut_unproven(run, units, n, i);
    }
}

/// The first `n` units of a server's run are a server's run, of the history it had then.
#[verifier::spinoff_prover]
pub proof fn lemma_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n <= units.len(),
    ensures
        server_ok_run(run[n].hist, cfg, run.take(n + 1), units.take(n)),
{
    hide(run_ok);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    lemma_cut_ok(h, cfg, run, units, n);
    lemma_cut_views(run, units, n);
    lemma_cut_conns(run, n);
    lemma_cut_shakes(run, units, n);
    lemma_cut_resets(run, units, n);
    lemma_cut_closes(run, units, n);
    lemma_cut_reads(run, units, n);
    lemma_cut_share(run, units, n);
    crate::order::lemma_order_cut(run, units, n);
}

proof fn lemma_cut_drawn(run: Seq<SpecServer>, units: Seq<Unit>, n: int, k: int)
    requires
        run.len() == units.len() + 1,
        0 <= k <= n <= units.len(),
    ensures
        drawn_to(run.take(n + 1), units.take(n), k) == drawn_to(run, units, k),
        k < n ==> place_of(run.take(n + 1), units.take(n), k) == place_of(run, units, k),
    decreases k,
{
    if k > 0 {
        lemma_cut_drawn(run, units, n, k - 1);
    }
}

/// ... with the same lives.
pub proof fn lemma_cut_lives(run: Seq<SpecServer>, units: Seq<Unit>, n: int, k: int)
    requires
        run.len() == units.len() + 1,
        0 <= k <= n <= units.len(),
    ensures
        led_of(run.take(n + 1), units.take(n), k) == led_of(run, units, k),
        whole_of(run.take(n + 1), units.take(n), k) == whole_of(run, units, k),
    decreases k,
{
    if k > 0 {
        lemma_cut_lives(run, units, n, k - 1);
        lemma_cut_drawn(run, units, n, k - 1);
    }
}

} // verus!

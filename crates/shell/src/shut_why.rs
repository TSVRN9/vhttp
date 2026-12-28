//! Why a connection that drains or is over got so: what its logs or its life say, or an earlier view that had begun to close, or that a timer ended.
//! A clock read of such a connection is judged by it (`shut_ticks.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::sent_shut::no_more;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::numbered::spent_all;
use quic::rfc_conn::pkt_closes;
use quic::route::ConnId;
use quictls::resets as quietness;
use quictls::shut::closes_it;

verus! {

/// A connection whose draining period a token began, its close unsent: its life says no `Reset` (`quietness::quiet`).
pub open spec fn drained_unsaid(v: quic::api_spec::conn_view::SpecConn) -> bool {
    v.v_phase_spec() is Draining && v.v_close_spec() is Some && !peer_end(v)
}

/// At view `m` slot `c`, there ever since, had begun to close or drain, or a timer ended it, as no later view says of it.
#[verifier::opaque]
pub open spec fn went_at(run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId) -> bool {
    stays(run, c, m, k) && ({
        ||| m < k && !no_more(run[m].slots[c].q) && times_out(run[m], units[m], run[m + 1], c)
        ||| m < k && run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing
        ||| drained_unsaid(run[m].slots[c].q.h3s.conn)
    })
}

/// Why a connection that drains or is over at view `k` got so, its life `a` there.
#[verifier::opaque]
pub open spec fn gone_for(run: Seq<SpecServer>, units: Seq<Unit>, a: Seq<Act>, k: int, c: ConnId) -> bool {
    let v = run[k].slots[c].q.h3s.conn;
    ||| peer_end(v) || closed_sent(v) || retire_end(v) || spent_all(v.out_log)
    ||| was_reset(a)
    ||| exists|m: int| 0 <= m <= k && #[trigger] went_at(run, units, m, k, c)
}

/// By recursion over the views, to the one where the connection stopped being open.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        no_more(run[k].slots[c].q),
    ensures
        gone_for(run, units, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, k, c),
    decreases k,
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, k);
    if k == 0 {
        reveal(server_ok_run);
        assert(false);
    }
    let i = k - 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    crate::drained::lemma_unit_has(h, cfg, run, units, i);
    assert(old.hist.is_prefix_of(new.hist)) by {
        assert(run_ok(h, cfg, run, units));
        assert(new.hist.take(old.hist.len() as int) == old.hist);
    }
    if !old.slots.contains_key(c) {
        lemma_gone_new(run, units, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, i, c);
        return;
    }
    crate::drain_told::lemma_unit_as(old, u, new, c);
    lemma_led_heard(h, cfg, run, units, i);
    assert(led_of(run, units, i).0.who.dom().contains(c));
    assert(stays(run, c, i, k)) by {
        assert forall|m: int| i <= m <= k implies (#[trigger] run[m]).slots.contains_key(c) by {
            assert(m == i || m == k);
        }
    }
    lemma_who_back(h, cfg, run, units, i, k, c);
    let (w, w3) = (led_of(run, units, i).0, led_of(run, units, k).0);
    let (x, y) = (w.ls[w.who[c]].acts, w3.ls[w3.who[c]].acts);
    assert(x.is_prefix_of(y));
    if no_more(old.slots[c].q) {
        lemma_gone_why(h, cfg, run, units, i, c);
        lemma_gone_carry(run, units, x, y, i, c);
    } else {
        crate::drain_told::lemma_told_upto(h, cfg, run, units, k);
        assert(crate::drain_told::told_drained(run[k], w3, c)) by {
            reveal(crate::drain_told::all_told);
        }
        lemma_gone_now(run, units, y, i, c);
    }
}

/// A connection over or draining in the unit that made it.
#[verifier::spinoff_prover]
proof fn lemma_gone_new(run: Seq<SpecServer>, units: Seq<Unit>, y: Seq<Act>, i: int, c: ConnId)
    requires
        unit_ok(run[i], units[i], run[i + 1]),
        !run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        no_more(run[i + 1].slots[c].q),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    let v = run[i + 1].slots[c].q.h3s.conn;
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(run[i], units[i], run[i + 1], c);
    let c0 = quictls::ends::lemma_over_accept(d, 0, now, r, tp, run[i + 1].slots[c].q, ev);
    reveal(quictls::ends::call_over);
    if v.v_phase_spec() is Draining {
        assert(quictls::resets::peer_closed(c0, v));
        assert(pkt_closes(v.rx_log[v.rx_log.len() - 1]));
    }
}

/// ... by the unit that found it open or closing.
#[verifier::spinoff_prover]
proof fn lemma_gone_now(run: Seq<SpecServer>, units: Seq<Unit>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        stays(run, c, i, i + 1),
        !no_more(run[i].slots[c].q),
        no_more(run[i + 1].slots[c].q),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram, units[i] is Timer),
        units[i] is Timer && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(
            run[i], units[i], run[i + 1], c),
        quietness::quiet(run[i + 1].slots[c].q.h3s.conn) && !peer_end(run[i + 1].slots[c].q.h3s.conn) ==> was_reset(y),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    reveal(went_at);
    let k = i + 1;
    let (p, v) = (run[i].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn);
    assert(run[i].slots.contains_key(c) && run[k].slots.contains_key(c));
    if p.v_phase_spec() is Closing {
        assert(went_at(run, units, i, k, c));
    } else if v.v_phase_spec() is Draining {
        if quictls::resets::peer_closed(p, v) {
            assert(pkt_closes(v.rx_log[v.rx_log.len() - 1]));
        } else if !peer_end(v) && v.v_close_spec() is Some {
            assert(stays(run, c, k, k));
            assert(went_at(run, units, k, k, c));
        }
    } else if times_out(run[i], units[i], run[k], c) {
        assert(went_at(run, units, i, k, c));
    }
}

/// What was so of a connection that drains or is over stays so.
#[verifier::spinoff_prover]
proof fn lemma_gone_carry(run: Seq<SpecServer>, units: Seq<Unit>, x: Seq<Act>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        stays(run, c, i, i + 1),
        gone_for(run, units, x, i, c),
        x.is_prefix_of(y),
        no_more(run[i].slots[c].q),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram, units[i] is Timer),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    let k = i + 1;
    let (p, v) = (run[i].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn);
    assert(v.rx_log == p.rx_log);
    quic::api_spec::numbered::lemma_spent_grown(p.out_log, v.out_log);
    if closed_sent(p) {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(p);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
        let n = choose|n: int| 0 <= n < p.v_out_log().len() && closes_it(#[trigger] p.v_out_log()[n]);
        assert(closes_it(v.v_out_log()[n]));
    }
    if was_reset(x) {
        let n = choose|n: int| 0 <= n < x.len() && (#[trigger] x[n]) is Reset;
        assert(y[n] == x[n]);
    }
    if exists|m: int| 0 <= m <= i && #[trigger] went_at(run, units, m, i, c) {
        let m = choose|m: int| 0 <= m <= i && #[trigger] went_at(run, units, m, i, c);
        reveal(went_at);
        assert(stays(run, c, m, k)) by {
            assert forall|n: int| m <= n <= k implies (#[trigger] run[n]).slots.contains_key(c) by {
                if n < k {
                    assert(m <= n <= i);
                }
            }
        }
        assert(went_at(run, units, m, k, c));
    }
}

} // verus!

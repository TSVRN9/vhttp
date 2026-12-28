//! `master::reset_let` of the server's own lives: a `Reset` that ended a connection which had closed (`client_reset::shut_for`) stands behind a reason
//! for the close, in the acts before it, and the life takes in nothing from that close on (RFC 9000 §10.3.1).
//!
//! Both are found where the act was added: at the view before the unit the connection was closing (`over_why::lemma_closing_end`), or the unit's
//! datagram closed it and was its reset too (`over_why::lemma_view_fell`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::*;
use crate::exact::*;
use crate::gone_told::run_told;
use crate::lives::*;
use crate::master::*;
use crate::over::over_since;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The unit that added act `i` of life `j`.
#[verifier::spinoff_prover]
proof fn lemma_added_by(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int, i: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= i < led_of(run, units, m).0.ls[j].acts.len(),
    ensures
        0 <= k < m,
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
    decreases m,
{
    hide(server_ok_run);
    if m > 0 && j < led_of(run, units, m - 1).0.ls.len() && i < led_of(run, units, m - 1).0.ls[j].acts.len() {
        lemma_added_by(h, cfg, run, units, m - 1, j, i)
    } else {
        m - 1
    }
}

/// A closing connection's life at view `k` is the first acts of the life in the end.
proof fn lemma_acts_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int) -> (n: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        n == led_of(run, units, k).0.ls[j].acts.len(),
        ls[j].acts.take(n) == led_of(run, units, k).0.ls[j].acts,
{
    hide(server_ok_run);
    reveal(run_told);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    let a = led_of(run, units, k).0.ls[j].acts;
    assert(ls[j].acts.take(a.len() as int) =~= a);
    a.len() as int
}

/// The connection was closing before.
#[verifier::spinoff_prover]
proof fn lemma_shut_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, c: ConnId) -> (n: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        0 <= j < ls.len() && j < led_of(run, units, k).0.ls.len(),
        n == led_of(run, units, k).0.ls[j].acts.len(),
        closed_so(h, cfg, ls[j], n),
{
    lemma_over_at(h, cfg, run, units, ls, k, j, c);
    let n = lemma_acts_then(h, cfg, run, units, ls, k, j);
    crate::over_why::lemma_closing_end(h, cfg, run, units, ls, k, c);
    reveal(closed_so);
    n
}

proof fn lemma_over_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        0 <= j < ls.len() && j < led_of(run, units, k).0.ls.len(),
        over_since(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    reveal(run_told);
    crate::over::lemma_over(h, cfg, run, units, ls, k, c, j);
}

/// Life `j`, led by slot `c`, ends at view `k` with its act `i`, a `Reset`.
#[verifier::opaque]
spec fn reset_at(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, i: int, c: ConnId) -> bool {
    let w = led_of(run, units, k).0;
    &&& w.who.contains_key(c) && w.who[c] == j
    &&& 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && ls[j].acts[i] is Reset
    &&& j < w.ls.len() && w.ls[j].acts.len() == i + 1 && w.ls[j].acts.last() is Reset && w.ls[j].acts.drop_last() == ls[j].acts.take(i)
}

/// It took in nothing from there on.
#[verifier::spinoff_prover]
proof fn lemma_over_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        reset_at(run, units, ls, k, j, i, c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        over_since(ls[j], i),
{
    reveal(reset_at);
    lemma_over_at(h, cfg, run, units, ls, k, j, c);
}

/// The unit that reset the connection closed it, too: its acts before the `Reset` have why.
#[verifier::spinoff_prover]
proof fn lemma_why_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        reset_at(run, units, ls, k, j, i, c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        run[k].slots[c].q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && quictls::why_known::reason_by(false, run[k].slots[c].q, x),
        over_since(ls[j], i),
    ensures
        closed_so(h, cfg, ls[j], i),
{
    hide(over_since);
    hide(one_clock);
    hide(close_known);
    hide(quictls::why_known::reason_by);
    let (w, a) = (led_of(run, units, k).0, ls[j].acts.take(i));
    reveal(reset_at);
    crate::over_why::lemma_slot_said(h, cfg, run, units, ls, k, c);
    crate::over_why::lemma_view_fell(h, cfg, ls, w.owner, j, run[k].hist, w.ls[j], a, run[k].slots[c].q);
    reveal(closed_so);
}

/// A `Reset` of a connection that had closed.
#[verifier::spinoff_prover]
proof fn lemma_shut_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, i: int, c: ConnId) -> (n: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        j < led_of(run, units, k).0.ls.len() ==> led_of(run, units, k).0.ls[j].acts.len() <= i,
        reset_at(run, units, ls, k + 1, j, i, c),
        shut_for(run[k].slots[c].q, run[k + 1].slots[c].q),
    ensures
        0 <= n <= i,
        closed_so(h, cfg, ls[j], n),
{
    hide(one_clock);
    hide(quictls::why_known::reason_by);
    if run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing {
        lemma_shut_before(h, cfg, run, units, ls, k, j, c)
    } else {
        lemma_over_then(h, cfg, run, units, ls, k + 1, j, i, c);
        lemma_why_then(h, cfg, run, units, ls, k + 1, j, i, c);
        assert(0 <= i) by {
            reveal(reset_at);
        }
        i
    }
}

/// One `Reset`.
#[verifier::spinoff_prover]
proof fn lemma_let(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, i: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= j < ls.len() && 0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Reset { at } && token_to(h, ls[j].acts.take(i), at),
    ensures
        reset_let(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]->Reset_at),
{
    hide(server_ok_run);
    let e = units.len() as int;
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(ls == led_of(run, units, e).0.ls) by {
        reveal(run_told);
        reveal(lives_are);
    }
    let k = lemma_added_by(h, cfg, run, units, e, j, i);
    assert(lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    let b = led_of(run, units, k + 1).0.ls[j].acts;
    assert(b == ls[j].acts.take(b.len() as int));
    assert(b[i] == ls[j].acts[i]);
    assert(b.take(i) =~= ls[j].acts.take(i));
    let c = lemma_reset_told(h, cfg, run, units, k, j, i);
    if !reset_ok(h, ls[j].acts.take(i), ls[j].acts[i]->Reset_at) {
        assert(b.drop_last() =~= ls[j].acts.take(i));
        assert(reset_at(run, units, ls, k + 1, j, i, c)) by {
            reveal(reset_at);
        }
        let n = lemma_shut_told(h, cfg, run, units, ls, k, j, i, c);
        assert(closed_so(h, cfg, ls[j], n));
    }
}

/// Every reset of the run's lives was one to take, and no datagram is two connections'.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> acts_reset(h, cfg, #[trigger] ls[j]),
        owned_once(ls),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_lift_resets(h, cfg, run, units, ls);
    assert forall|j: int| 0 <= j < ls.len() implies acts_reset(h, cfg, #[trigger] ls[j]) by {
        assert forall|i: int| 0 <= i < ls[j].acts.len() implies ((#[trigger] ls[j].acts[i]) matches Act::Reset { at } ==> this_turns(
            h, ls[j].acts.take(i), at) && reset_let(h, cfg, ls[j], ls[j].acts.take(i), at)) by {
            if ls[j].acts[i] is Reset {
                lemma_let(h, cfg, run, units, ls, j, i);
            }
        }
        reveal(acts_reset);
    }
}

} // verus!

//! A CONNECTION_CLOSE with H3_NO_ERROR is not sent for an error (`master::closes_quiet`; RFC 9000 §11): only a stopping server's step closes with
//! that code, on a connection that was open, so that nothing had to end it then, and the request to stop had been read. So a life that sends it
//! has a point after that reading where nothing had to end it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::{lemma_quiet_step, lemma_stop_kept, quiet_shut, stop_ticked, app_shut, has_shut, shut_code};
use crate::h3_run::acts_before;
use crate::heard::*;
use crate::exact::*;
use crate::parted::wrote_on;
use crate::h3_told::*;
use crate::heeds::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::timely::*;
use crate::why_run::*;
use h3::codes::H3_NO_ERROR;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::route::ConnId;

verus! {

/// By the acts `a` of `l` there had been a point, after a clock read that followed the request to stop, with nothing to end it.
#[verifier::opaque]
pub open spec fn hushed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|n: int| 0 <= n <= a.len() && stop_ticked(h, a.take(n)) && no_end(h, cfg, l, #[trigger] a.take(n))
}

/// It stays so of more acts and of a life that grew.
#[verifier::spinoff_prover]
proof fn lemma_hushed_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        hushed(h, cfg, l, a),
        life_grows(l, m),
        a.is_prefix_of(b),
    ensures
        hushed(h, cfg, m, b),
{
    reveal(hushed);
    let n = choose|n: int| 0 <= n <= a.len() && stop_ticked(h, a.take(n)) && no_end(h, cfg, l, #[trigger] a.take(n));
    assert(b.take(n) =~= a.take(n)) by {
        assert(a =~= b.take(a.len() as int));
    }
    lemma_no_end_grows(h, cfg, l, m, a.take(n));
    assert(0 <= n <= b.len());
}

/// The step that closes: the connection was open, and the clock had been read since the request.
#[verifier::spinoff_prover]
proof fn lemma_hushed_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        stop_ticked(h, a),
        no_end(h, cfg, l, a),
        life_grows(l, m),
        a.is_prefix_of(b),
    ensures
        hushed(h, cfg, m, b),
{
    assert(hushed(h, cfg, l, a)) by {
        reveal(hushed);
        assert(a.take(a.len() as int) =~= a);
    }
    lemma_hushed_grows(h, cfg, l, m, a, b);
}

/// Each life whose slot holds a connection closed with H3_NO_ERROR.
#[verifier::opaque]
pub open spec fn all_hushed(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && quiet_shut(s.slots[c].q) ==> hushed(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts)
}

/// Before each datagram that says H3_NO_ERROR.
pub open spec fn sent_hushed(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int) -> bool {
    l.acts[i] matches Act::Sent { ps, .. } ==> says_no_error(ps) ==> hushed(h, cfg, l, l.acts.take(i))
}

#[verifier::opaque]
pub open spec fn lives_hushed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> #[trigger] sent_hushed(h, cfg, ls[j], i)
}

/// A datagram that says H3_NO_ERROR, among those a connection sent, is that connection's close.
#[verifier::spinoff_prover]
proof fn lemma_says_shut(s: SpecServer, w: World, c: ConnId, i: int)
    requires
        lives_shut(s, w),
        w.who.contains_key(c),
        0 <= i < w.ls[w.who[c]].acts.len(),
        w.ls[w.who[c]].acts[i] matches Act::Sent { ps, .. } && says_no_error(ps),
    ensures
        quiet_shut(s.slots[c].q),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    let ps = l.acts[i]->Sent_ps;
    reveal(lives_shut);
    reveal(logs_ok);
    assert(sents(l.acts) == sent_log(q)) by {
        assert(logs_ok(s, w));
    }
    crate::shut::lemma_sent_place(l.acts, i);
    let k = sents(l.acts.take(i)).len() as int;
    assert(recorded(ps, q.v_conn_spec())) by {
        reveal(shut_by);
        assert(recorded(sents(l.acts)[k], q.v_conn_spec()));
    }
    reveal(says_no_error);
    let (m, x) = choose|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && (#[trigger] ps[m].frames[x]
        matches SpecFrame::ConnectionClose { app, error_code, .. } && app && error_code == H3_NO_ERROR);
    assert(ps[m].frames[x] is ConnectionClose);
    assert(has_close(sent_log(q)[k]));
    assert(app_shut(q) && shut_code(q) == H3_NO_ERROR);
    reveal(quiet_shut);
}

/// The life of slot `c`, one unit on.
#[verifier::spinoff_prover]
proof fn lemma_hushed_slot(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_adds(old, u, new, w, w2),
        all_hushed(h, cfg, old, w),
        opens_fine(h, cfg, old, w),
        old.hist.is_prefix_of(h),
        w2.who.contains_key(c),
        quiet_shut(new.slots[c].q),
        quiet_shut(new.slots[c].q) ==> old.slots.contains_key(c) && (quiet_shut(old.slots[c].q) || u is Part && conn_open(old.slots[c].q) && stop_ticked(
            old.hist, w.ls[w2.who[c]].acts)),
    ensures
        hushed(h, cfg, w2.ls[w2.who[c]], w2.ls[w2.who[c]].acts),
{
    reveal(unit_adds);
    let j = w2.who[c];
    let (a, m) = (acts_before(w, j), w2.ls[j]);
    let l = w.ls[j];
    assert(a == l.acts && life_grows(l, m) && w.who.contains_key(c) && w.who[c] == j);
    if quiet_shut(old.slots[c].q) {
        assert(hushed(h, cfg, l, a)) by {
            reveal(all_hushed);
        }
        lemma_hushed_grows(h, cfg, l, m, a, m.acts);
    } else {
        assert(no_end(h, cfg, l, a)) by {
            reveal(opens_fine);
        }
        lemma_stop_kept(old.hist, h, a, a);
        lemma_hushed_now(h, cfg, l, m, a, m.acts);
    }
}

/// Act `i` of life `j`, a datagram.
#[verifier::spinoff_prover]
proof fn lemma_hushed_sent(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, i: int)
    requires
        unit_adds(old, u, new, w, w2),
        all_hushed(h, cfg, old, w),
        lives_hushed(h, cfg, w.ls),
        lives_shut(new, w2),
        u is Transmit ==> forall|c: ConnId| #[trigger] w2.who.contains_key(c) && quiet_shut(new.slots[c].q) ==> quiet_shut(old.slots[c].q),
        0 <= j < w2.ls.len(),
        0 <= i < w2.ls[j].acts.len(),
    ensures
        sent_hushed(h, cfg, w2.ls[j], i),
{
    reveal(unit_adds);
    let (a, m) = (acts_before(w, j), w2.ls[j]);
    if j < w.ls.len() {
        assert(life_grows(w.ls[j], m));
        assert(a =~= m.acts.take(a.len() as int));
    }
    if m.acts[i] is Sent && says_no_error(m.acts[i]->Sent_ps) {
        let b = m.acts.take(i);
        let l = w.ls[j];
        if i < a.len() {
            assert(l.acts[i] == m.acts[i]);
            assert(l.acts.take(i) =~= b);
            assert(sent_hushed(h, cfg, l, i)) by {
                reveal(lives_hushed);
            }
            lemma_hushed_grows(h, cfg, l, m, b, b);
        } else {
            let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w2.who.contains_key(c) && w.who[c] == j && w2.who[c] == j;
            lemma_says_shut(new, w2, c, i);
            assert(hushed(h, cfg, l, a)) by {
                reveal(all_hushed);
            }
            assert(b.take(a.len() as int) =~= a);
            lemma_hushed_grows(h, cfg, l, m, a, b);
        }
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_hushed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_hushed(h, cfg, run[k], led_of(run, units, k).0),
        lives_hushed(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    if k > 0 {
        lemma_hushed_upto(h, cfg, run, units, k - 1);
        lemma_hushed_next(h, cfg, run, units, k - 1);
    } else {
        assert(all_hushed(h, cfg, run[0], led_of(run, units, 0).0) && lives_hushed(h, cfg, led_of(run, units, 0).0.ls)) by {
            reveal(led_of);
            reveal(all_hushed);
            reveal(lives_hushed);
        }
    }
}

/// One unit of the run.
#[verifier::spinoff_prover]
proof fn lemma_hushed_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        all_hushed(h, cfg, run[i], led_of(run, units, i).0),
        lives_hushed(h, cfg, led_of(run, units, i).0.ls),
    ensures
        all_hushed(h, cfg, run[i + 1], led_of(run, units, i + 1).0),
        lives_hushed(h, cfg, led_of(run, units, i + 1).0.ls),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    lemma_opens_fine(h, cfg, run, units, i);
    lemma_view_logs(h, cfg, run, units, i);
    lemma_adds(h, cfg, run, units, i);
    lemma_filled_acts(run, units, i);
    crate::shut::lemma_shut_upto(h, cfg, run, units, i + 1);
    let (old, u, new, w, w2) = (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies (quiet_shut(new.slots[c].q) ==> old.slots.contains_key(c) && (quiet_shut(
        old.slots[c].q) || u is Part && conn_open(old.slots[c].q) && stop_ticked(old.hist, w.ls[w2.who[c]].acts))) by {
        lemma_quiet_step(h, cfg, run, units, i, c);
    }
    lemma_hushed_unit(h, cfg, old, u, new, w, w2);
}

#[verifier::spinoff_prover]
proof fn lemma_hushed_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_adds(old, u, new, w, w2),
        all_hushed(h, cfg, old, w),
        opens_fine(h, cfg, old, w),
        old.hist.is_prefix_of(h),
        lives_hushed(h, cfg, w.ls),
        lives_shut(new, w2),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> (quiet_shut(new.slots[c].q) ==> old.slots.contains_key(c) && (quiet_shut(old.slots[c].q)
            || u is Part && conn_open(old.slots[c].q) && stop_ticked(old.hist, w.ls[w2.who[c]].acts))),
    ensures
        all_hushed(h, cfg, new, w2),
        lives_hushed(h, cfg, w2.ls),
{
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && quiet_shut(new.slots[c].q) implies hushed(h, cfg, w2.ls[w2.who[c]], w2.ls[w2.who[c]].acts) by {
        lemma_hushed_slot(h, cfg, old, u, new, w, w2, c);
    }
    assert(all_hushed(h, cfg, new, w2)) by {
        reveal(all_hushed);
    }
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() implies #[trigger] sent_hushed(h, cfg, w2.ls[j], i) by {
        lemma_hushed_sent(h, cfg, old, u, new, w, w2, j, i);
    }
    reveal(lives_hushed);
}

/// `closes_quiet` of a life each of whose datagrams is hushed.
#[verifier::spinoff_prover]
proof fn lemma_life_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] sent_hushed(h, cfg, l, i),
        wrote_on(l, l),
        tp_known(h, cfg, l.tp),
    ensures
        closes_quiet(h, cfg, l),
{
    hide(must_close);
    reveal(closes_quiet);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> says_no_error(ps) ==> quiet_once(h, cfg, l,
        l.acts.take(i))) by {
        if l.acts[i] is Sent && says_no_error(l.acts[i]->Sent_ps) {
            assert(sent_hushed(h, cfg, l, i));
            reveal(quiet_once);
            reveal(hushed);
            let a = l.acts.take(i);
            let n = choose|n: int| 0 <= n <= a.len() && stop_ticked(h, a.take(n)) && no_end(h, cfg, l, #[trigger] a.take(n));
            reveal(no_end);
            assert(!must_close(h, cfg, l, a.take(n)));
            let b = a.take(n);
            let t = choose|t: int| 0 <= t < b.len() && (#[trigger] b[t] matches Act::Tick { at } && 0 <= at <= h.len() && stopped(h, at));
            assert(b[t] == a[t]);
        }
    }
}

/// `closes_quiet` of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        closes_quiet(h, cfg, ls[j]),
{
    hide(server_ok_run);
    lemma_hushed_upto(h, cfg, run, units, units.len() as int);
    assert(lives_hushed(h, cfg, ls)) by {
        reveal(lives_are)
    }
    crate::reasons::lemma_began(h, cfg, ls, j);
    crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    assert forall|i: int| 0 <= i < ls[j].acts.len() implies #[trigger] sent_hushed(h, cfg, ls[j], i) by {
        reveal(lives_hushed);
    }
    lemma_life_quiet(h, cfg, ls[j]);
}

} // verus!

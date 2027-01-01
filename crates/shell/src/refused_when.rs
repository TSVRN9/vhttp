//! `Refused` of `master::act_ok`: a packet is refused only while the connection is up (`still_up`). The unit that refuses one took up its
//! datagram with the connection open, and so with nothing that had ended it (`timely::opens_fine`); and a connection refuses one packet at
//! most, for that closes it (quictls `refused_said`). By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::blind_timely::*;
use crate::close_said::lemma_first_shut;
use crate::drained::{all_drained, lemma_drained_upto};
use crate::exact::*;
use crate::h3_run::acts_before;
use crate::h3_told::{is_said, lemma_moved};
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::parted::wrote_on;
use crate::shut::*;
use crate::strip::*;
use crate::theorem::*;
use crate::timely::*;
use crate::why_run::*;
use quic::api_spec::conn_api::route_spec;
use quic::codes::KEY_UPDATE_ERROR;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_link::{none_refused, refused_said};
use quictls::api_spec::tls_broke::clean;
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// One refusal
// =====================================================================================================================

spec fn is_bad(e: TlsCall) -> bool {
    e is Bad && kept(e)
}

/// How many packets the entries `x` refused, but for KEY_UPDATE_ERROR.
spec fn bads(x: Seq<TlsCall>) -> nat
    decreases x.len(),
{
    if x.len() == 0 {
        0
    } else {
        bads(x.drop_last()) + if is_bad(x.last()) { 1nat } else { 0 }
    }
}

proof fn lemma_bads_norm(x: Seq<TlsCall>)
    ensures
        bads(norm(x)) == bads(x),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        lemma_bads_norm(y);
        if kept(x.last()) {
            let e = plain(x.last(), seen_in(y, x.last()));
            assert(norm(y).push(e).drop_last() =~= norm(y));
            assert(is_bad(e) == is_bad(x.last()));
        }
    }
}

proof fn lemma_bad_in(x: Seq<TlsCall>, i: int)
    requires
        0 <= i < x.len(),
        is_bad(x[i]),
    ensures
        bads(x) >= 1,
    decreases x.len(),
{
    if i < x.len() - 1 {
        lemma_bad_in(x.drop_last(), i);
    }
}

proof fn lemma_two_bads(x: Seq<TlsCall>, i: int, k: int)
    requires
        0 <= i < k < x.len(),
        is_bad(x[i]),
        is_bad(x[k]),
    ensures
        bads(x) >= 2,
    decreases x.len(),
{
    let y = x.drop_last();
    if k < x.len() - 1 {
        lemma_two_bads(y, i, k);
    } else {
        lemma_bad_in(y, i);
    }
}

proof fn lemma_none_bad(x: Seq<TlsCall>)
    requires
        forall|i: int| 0 <= i < x.len() ==> !(#[trigger] x[i] is Bad),
    ensures
        bads(x) == 0,
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_none_bad(x.drop_last());
    }
}

proof fn lemma_one_bad(x: Seq<TlsCall>)
    requires
        forall|i: int, j: int| 0 <= i < j < x.len() && #[trigger] x[i] is Bad ==> !(#[trigger] x[j] is Bad),
    ensures
        bads(x) <= 1,
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        if x.last() is Bad {
            assert forall|i: int| 0 <= i < y.len() implies !(#[trigger] y[i] is Bad) by {
                assert(x[i] == y[i]);
                assert(x[x.len() - 1] is Bad);
            }
            lemma_none_bad(y);
        } else {
            lemma_one_bad(y);
        }
    }
}

/// The life of a connection refused one packet at most.
#[verifier::spinoff_prover]
proof fn lemma_refused_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: quictls::api_spec::qs_view::SpecQuicServer, i: int, k: int)
    requires
        slot_told(h, cfg, l, q),
        refused_said(q.h3s.conn, q.log),
        0 <= i < k < l.acts.len(),
        l.acts[k] is Refused,
    ensures
        !(l.acts[i] is Refused),
{
    if l.acts[i] is Refused {
        let x = raw(h, l.acts);
        assert(is_bad(x[i]) && is_bad(x[k]) && norm(x) == norm(q.log)) by {
            reveal(told_by);
            reveal(acts_in);
        }
        lemma_two_bads(x, i, k);
        lemma_bads_norm(x);
        lemma_bads_norm(q.log);
        reveal(refused_said);
        lemma_one_bad(q.log);
    }
}

/// The life of a connection that is open refused none.
#[verifier::spinoff_prover]
pub proof fn lemma_open_refused(s: SpecServer, w: World, c: ConnId, i: int)
    requires
        heard_ok(s, w),
        all_led(s, w),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= i < w.ls[w.who[c]].acts.len(),
    ensures
        !(w.ls[w.who[c]].acts[i] is Refused),
{
    let (h, l, q) = (s.hist, w.ls[w.who[c]], s.slots[c].q);
    assert(slot_told(h, s.cfg, l, q)) by {
        reveal(heard_ok);
    }
    assert(clean(q)) by {
        reveal(all_led);
    }
    if l.acts[i] is Refused {
        let x = raw(h, l.acts);
        assert(is_bad(x[i]) && norm(x) == norm(q.log)) by {
            reveal(told_by);
            reveal(acts_in);
        }
        lemma_bad_in(x, i);
        lemma_bads_norm(x);
        lemma_bads_norm(q.log);
        assert(bads(q.log) == 0) by {
            reveal(clean);
            reveal(none_refused);
            lemma_none_bad(q.log);
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// `still_up` after the acts `a` of `l`, and of any life it grows to, for the packet `x`, whose keys were in use.
#[verifier::opaque]
pub open spec fn up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    &&& closed_by_us(h, a) is None && !closed_by_them(h, a)
    &&& forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Refused)
    &&& exists|n: int| 0 <= n <= a.len() && no_end(h, cfg, l, #[trigger] a.take(n)) && !closed_by_them(h, a.take(n)) && at_once(a.push(x), n)
    &&& !keys_gone(h, cfg, l, a, x->Refused_p.kind)
}

pub open spec fn up_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int) -> bool {
    l.acts[i] is Refused ==> up(h, cfg, l, l.acts.take(i), l.acts[i])
}

#[verifier::opaque]
pub open spec fn lives_up(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> #[trigger] up_at(h, cfg, ls[j], i)
}

/// What a unit heard of a packet is of a life that a slot leads.
#[verifier::spinoff_prover]
proof fn lemma_taker(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int)
    requires
        world_ok(old, w),
        world_ok(new, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        acts_before(w, j).len() <= i < acts_next(old, u, new, w).ls[j].acts.len(),
        acts_next(old, u, new, w).ls[j].acts[i] is Refused || acts_next(old, u, new, w).ls[j].acts[i] is Opened,
    ensures
        led(acts_next(old, u, new, w), j),
{
    let (m, w1) = (moved_next(old, u, new, w), acts_next(old, u, new, w));
    lemma_moved(old, u, new, w);
    crate::h3_run::lemma_life_said(old, u, new, w, w1, j);
    if !led(w1, j) {
        assert(m.ls[j].acts == w1.ls[j].acts);
        assert(m.who == w1.who) by {
            reveal(acts_next);
        }
        lemma_taker_moved(old, u, new, w, j, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_taker_moved(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < moved_next(old, u, new, w).ls.len(),
        acts_before(w, j).len() <= i < moved_next(old, u, new, w).ls[j].acts.len(),
        moved_next(old, u, new, w).ls[j].acts[i] is Refused || moved_next(old, u, new, w).ls[j].acts[i] is Opened,
    ensures
        led(moved_next(old, u, new, w), j),
{
    reveal(moved_next);
    let m = moved_next(old, u, new, w);
    match u {
        Unit::Datagram { .. } => {
            match crate::theorem::shell_route(old, u->Datagram_d, u->Datagram_from) {
                SpecRoute::Existing(c) => if old.slots.contains_key(c) {
                    assert(w.who.dom().contains(c));
                    if m != w {
                        assert(m.who.contains_key(c) && m.who[c] == j);
                    }
                },
                SpecRoute::NewInitial => if new.slots != old.slots {
                    let c = new_slot(old, new);
                    assert(m.who.contains_key(c) && m.who[c] == j);
                },
                _ => {},
            }
        },
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            crate::fed_once::lemma_pumped(old, u, new);
            assert(w.who.dom().contains(c));
            assert(m.who.contains_key(c) && m.who[c] == j);
        },
        Unit::Transmit { slot, .. } => {
            assert(old.slots.dom().contains(slot));
            assert(w.who.dom().contains(slot));
            assert(m.who.contains_key(slot) && m.who[slot] == j);
        },
        _ => {},
    }
}

/// The view a unit began at, of a slot whose connection was open: nothing had ended it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_up(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, w: World, c: ConnId)
    requires
        opens_fine(h, cfg, old, w),
        lives_shut(old, w),
        all_drained(old, w),
        w.who.contains_key(c),
        old.slots[c].q.v_conn_spec().v_phase_spec() is Open,
    ensures
        no_end(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts),
        !closed_by_them(h, w.ls[w.who[c]].acts),
        closed_by_us(h, w.ls[w.who[c]].acts) is None,
{
    let (a, v) = (w.ls[w.who[c]].acts, old.slots[c].q.v_conn_spec());
    reveal(opens_fine);
    assert(!was_reset(a)) by {
        reveal(all_drained);
    }
    if closed_by_us(h, a) is Some {
        let (n, m, x) = lemma_first_shut(h, a);
        lemma_sent_place(a, n);
        assert(shut_by(sents(a), v)) by {
            reveal(lives_shut);
        }
        reveal(shut_by);
        assert(recorded(sents(a)[sents(a.take(n)).len() as int], v));
        assert(a[n]->Sent_ps[m].frames[x] is ConnectionClose);
    }
}

/// Acts with no datagram sent among them close nothing.
proof fn lemma_unclosed_on(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        closed_by_us(h, a.take(n)) is None,
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        closed_by_us(h, a) is None,
    decreases a.len() - n,
{
    if n < a.len() {
        let b = a.drop_last();
        assert(b.take(n) =~= a.take(n));
        lemma_unclosed_on(h, b, n);
        assert(!(a[a.len() - 1] is Sent));
    } else {
        assert(a.take(n) =~= a);
    }
}

/// The keys of a packet refused were in use.
#[verifier::spinoff_prover]
proof fn lemma_refused_keys(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, i: int)
    requires
        heard_ok(s, w),
        all_led(s, w),
        s.cfg == cfg,
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        0 <= i < w.ls[w.who[c]].acts.len(),
        w.ls[w.who[c]].acts[i] is Refused,
    ensures
        !discarded(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts.take(i), w.ls[w.who[c]].acts[i]->Refused_p.kind),
{
    let (m, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(quictls::api_spec::qs_link::refused_early(q.log)) by {
        reveal(all_led);
        reveal(refused_said);
    }
    assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::live_rx::lemma_told_refused(h, cfg, m, q.log, i);
}

/// The client had not closed the connection before a packet refused. (A reset before one: `resets_end`.)
#[verifier::spinoff_prover]
proof fn lemma_refused_unclosed(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, i: int)
    requires
        heard_ok(s, w),
        all_led(s, w),
        s.cfg == cfg,
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        0 <= i < w.ls[w.who[c]].acts.len(),
        w.ls[w.who[c]].acts[i] is Refused,
    ensures
        last_close(frames_in(h, w.ls[w.who[c]].acts.take(i))) is None,
{
    let (m, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(refused_said(q.h3s.conn, q.log)) by {
        reveal(all_led);
    }
    assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    assert(quictls::api_spec::qs_link::refused_unclosed(q.log)) by {
        reveal(refused_said);
    }
    let _ = crate::live_rx::lemma_told_unclosed(h, cfg, m, q.log, i);
}

/// A `Reset` that the step from `w` to `w2` added to a life is its last act.
#[verifier::opaque]
spec fn resets_end(w: World, w2: World) -> bool {
    forall|j: int, i: int| 0 <= j < w2.ls.len() && acts_before(w, j).len() <= i < w2.ls[j].acts.len() && (#[trigger] w2.ls[j].acts[i]) is Reset
        ==> w2.ls[j].acts.len() == i + 1
}

#[verifier::spinoff_prover]
proof fn lemma_resets_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        resets_end(led_of(run, units, k).0, led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    let (old, u, new, w, w3) = (run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    crate::drained::lemma_unit_has(h, cfg, run, units, k);
    let w2 = acts_next(old, u, new, w);
    assert forall|j: int, i: int| 0 <= j < w3.ls.len() && acts_before(w, j).len() <= i < w3.ls[j].acts.len() && (#[trigger] w3.ls[j].acts[i]) is Reset
        implies w3.ls[j].acts.len() == i + 1 by {
        assert(w3.ls[j].acts == w2.ls[j].acts);
        let _ = crate::client_reset::lemma_added_reset(old, u, new, w, j, i);
    }
    reveal(resets_end);
}

/// A packet that the unit refused.
#[verifier::spinoff_prover]
proof fn lemma_up_new(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, i: int)
    requires
        unit_adds(old, u, new, w, w2),
        opens_fine(h, cfg, old, w),
        lives_shut(old, w),
        all_drained(old, w),
        heard_ok(new, w2),
        all_led(new, w2),
        all_drained(new, w2),
        resets_end(w, w2),
        w2.who.contains_key(c),
        new.cfg == cfg,
        new.hist.is_prefix_of(h),
        acts_before(w, w2.who[c]).len() <= i < w2.ls[w2.who[c]].acts.len(),
        w2.ls[w2.who[c]].acts[i] is Refused,
    ensures
        up(h, cfg, w2.ls[w2.who[c]], w2.ls[w2.who[c]].acts.take(i), w2.ls[w2.who[c]].acts[i]),
{
    let j = w2.who[c];
    let (a, m) = (acts_before(w, j), w2.ls[j]);
    let (n, b) = (a.len() as int, m.acts.take(i));
    assert(0 <= j < w2.ls.len() && a.is_prefix_of(m.acts) && one_unit(m.acts, n, old.slots.contains_key(c) && gone_quiet(old, c))
        && !(u is Transmit) && (if old.slots.contains_key(c) { w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len() } else { j >= w.ls.len() })
        && (j < w.ls.len() ==> life_grows(w.ls[j], m)) && forall|x: int| n <= x < m.acts.len() ==> !(#[trigger] m.acts[x] is Sent)) by {
        reveal(unit_adds);
    }
    assert(b.take(n) =~= a);
    assert(no_end(h, cfg, m, a) && !closed_by_them(h, a) && closed_by_us(h, a) is None) by {
        if old.slots.contains_key(c) {
            assert(!gone_quiet(old, c)) by {
                assert(takes_in(m.acts[i]));
            }
            lemma_view_up(h, cfg, old, w, c);
            lemma_no_end_grows(h, cfg, w.ls[j], m, a);
        } else {
            assert(a =~= Seq::empty());
            lemma_empty_end(h, cfg, m);
            assert(frames_in(h, a) =~= Seq::empty());
        }
    }
    assert(at_once(b.push(m.acts[i]), n)) by {
        let d = b.push(m.acts[i]);
        assert(forall|x: int| 0 <= x < d.len() ==> #[trigger] d[x] == m.acts[x]);
    }
    assert(closed_by_us(h, b) is None) by {
        assert forall|x: int| n <= x < b.len() implies !((#[trigger] b[x]) is Sent) by {
            assert(b[x] == m.acts[x]);
        }
        lemma_unclosed_on(h, b, n);
    }
    assert forall|x: int| 0 <= x < b.len() implies !((#[trigger] b[x]) is Refused) by {
        assert(slot_told(new.hist, new.cfg, m, new.slots[c].q)) by {
            reveal(heard_ok);
        }
        assert(refused_said(new.slots[c].q.h3s.conn, new.slots[c].q.log)) by {
            reveal(all_led);
        }
        lemma_refused_once(new.hist, new.cfg, m, new.slots[c].q, x, i);
        assert(b[x] == m.acts[x]);
    }
    assert(!keys_gone(h, cfg, m, b, m.acts[i]->Refused_p.kind)) by {
        lemma_refused_keys(h, cfg, new, w2, c, i);
        reveal(keys_gone);
    }
    lemma_refused_unclosed(h, cfg, new, w2, c, i);
    // Nor reset: not before the unit, and one that the unit added comes last.
    assert(!was_reset(b)) by {
        assert forall|x: int| 0 <= x < b.len() implies !((#[trigger] b[x]) is Reset) by {
            assert(b[x] == m.acts[x]);
            if x < n {
                assert(a[x] == b[x]);
            } else if b[x] is Reset {
                reveal(resets_end);
                assert(m.acts.len() == x + 1);
            }
        }
    }
    reveal(up);
}

/// It holds of a life that `l` grew to.
#[verifier::spinoff_prover]
proof fn lemma_up_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, x: Act)
    requires
        up(h, cfg, l, a, x),
        life_grows(l, m),
    ensures
        up(h, cfg, m, a, x),
{
    reveal(up);
    let n = choose|n: int| 0 <= n <= a.len() && no_end(h, cfg, l, #[trigger] a.take(n)) && !closed_by_them(h, a.take(n)) && at_once(a.push(x), n);
    lemma_no_end_grows(h, cfg, l, m, a.take(n));
    reveal(keys_gone);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, a);
}

// =====================================================================================================================
// Along the run
// =====================================================================================================================

/// What one step of the run has.
#[verifier::spinoff_prover]
proof fn lemma_step_has(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_adds(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0),
        opens_fine(h, cfg, run[k], led_of(run, units, k).0),
        lives_shut(run[k], led_of(run, units, k).0),
        all_drained(run[k], led_of(run, units, k).0),
        all_drained(run[k + 1], led_of(run, units, k + 1).0),
        resets_end(led_of(run, units, k).0, led_of(run, units, k + 1).0),
        heard_ok(run[k + 1], led_of(run, units, k + 1).0),
        all_led(run[k + 1], led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    lemma_adds(h, cfg, run, units, k);
    lemma_opens_fine(h, cfg, run, units, k);
    lemma_shut_upto(h, cfg, run, units, k);
    lemma_drained_upto(h, cfg, run, units, k);
    lemma_drained_upto(h, cfg, run, units, k + 1);
    lemma_resets_end(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
    lemma_led_known(h, cfg, run, units, k + 1);
}

/// The slot of a life that a unit heard a packet for.
#[verifier::spinoff_prover]
pub proof fn lemma_taker_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        acts_before(led_of(run, units, k).0, j).len() <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Refused || led_of(run, units, k + 1).0.ls[j].acts[i] is Opened,
    ensures
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == j,
{
    hide(server_ok_run);
    let (old, u, new, w) = (run[k], units[k], run[k + 1], led_of(run, units, k).0);
    crate::wrote::lemma_led_told(h, cfg, run, units, k);
    lemma_filled_acts(run, units, k);
    let w1 = acts_next(old, u, new, w);
    crate::h3_run::lemma_step_facts(h, cfg, run, units, k);
    assert(world_ok(new, w1)) by {
        reveal(crate::h3_run::worlds_on);
    }
    lemma_taker(old, u, new, w, j, i);
    crate::wrote::leader(w1, j)
}

/// One act, after one more unit.
#[verifier::spinoff_prover]
proof fn lemma_up_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: int, j: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= z < units.len(),
        lives_up(h, cfg, led_of(run, units, z).0.ls),
        0 <= j < led_of(run, units, z + 1).0.ls.len(),
        0 <= i < led_of(run, units, z + 1).0.ls[j].acts.len(),
    ensures
        up_at(h, cfg, led_of(run, units, z + 1).0.ls[j], i),
{
    hide(server_ok_run);
    let k = z + 1;
    lemma_step_has(h, cfg, run, units, z);
    crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k);
    let (w, w2) = (led_of(run, units, z).0, led_of(run, units, k).0);
    assert(grows(w.ls, w2.ls)) by {
        reveal(unit_adds);
    }
    let m = w2.ls[j];
    if m.acts[i] is Refused {
        if i < acts_before(w, j).len() {
            let l = w.ls[j];
            assert(life_grows(l, m));
            assert(l.acts =~= m.acts.take(l.acts.len() as int));
            assert(l.acts[i] == m.acts[i]);
            assert(l.acts.take(i) =~= m.acts.take(i));
            assert(up_at(h, cfg, l, i)) by {
                reveal(lives_up);
            }
            lemma_up_grows(h, cfg, l, m, m.acts.take(i), m.acts[i]);
        } else {
            let c = lemma_taker_at(h, cfg, run, units, z, j, i);
            lemma_up_new(h, cfg, run[z], units[z], run[k], w, w2, c, i);
        }
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_up_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_up(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let z = k - 1;
        lemma_up_upto(h, cfg, run, units, z);
        let ls = led_of(run, units, k).0.ls;
        assert forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies #[trigger] up_at(h, cfg, ls[j], i) by {
            lemma_up_next(h, cfg, run, units, z, j, i);
        }
        reveal(lives_up);
    } else {
        reveal(lives_up);
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Every packet that the life refused, it did while it was up, and with the keys of its space in use.
#[verifier::opaque]
pub open spec fn refused_up(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() && (#[trigger] l.acts[n]) is Refused ==> still_up(h, cfg, l, l.acts.take(n), l.acts[n])
        && !keys_gone(h, cfg, l, l.acts.take(n), l.acts[n]->Refused_p.kind)
}

#[verifier::spinoff_prover]
proof fn lemma_up_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        up(h, cfg, l, a, x),
        wrote_on(l, l),
        tp_known(h, cfg, l.tp),
    ensures
        still_up(h, cfg, l, a, x),
        !keys_gone(h, cfg, l, a, x->Refused_p.kind),
{
    hide(must_close);
    reveal(up);
    let n = choose|n: int| 0 <= n <= a.len() && no_end(h, cfg, l, #[trigger] a.take(n)) && !closed_by_them(h, a.take(n)) && at_once(a.push(x), n);
    reveal(no_end);
    assert(!must_close(h, cfg, l, a.take(n)));
}

/// Of the lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_up(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        refused_up(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_up_upto(h, cfg, run, units, units.len() as int);
    assert(lives_up(h, cfg, ls)) by {
        reveal(lives_are);
    }
    crate::reasons::lemma_began(h, cfg, ls, j);
    crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    assert forall|n: int| 0 <= n < l.acts.len() && (#[trigger] l.acts[n]) is Refused implies still_up(h, cfg, l, l.acts.take(n), l.acts[n])
        && !keys_gone(h, cfg, l, l.acts.take(n), l.acts[n]->Refused_p.kind) by {
        assert(up_at(h, cfg, l, n)) by {
            reveal(lives_up);
        }
        lemma_up_still(h, cfg, l, l.acts.take(n), l.acts[n]);
    }
    reveal(refused_up);
}

// ---- the whole life ----------------------------------------------------------------------------------------------------------

/// `still_up` reads nothing of loss recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_still_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, x: Act, y: Act)
    requires
        alike(l, m, a, b),
        x is Refused,
        blank(x) == blank(y),
        still_up(h, cfg, l, a, x),
    ensures
        still_up(h, cfg, m, b, y),
{
    hide(must_close);
    assert(closed_by_us(h, b) is None) by {
        lemma_strip_shut(h, a);
        lemma_strip_shut(h, b);
    }
    if closed_by_them(h, b) {
        lemma_them_same(h, cfg, m, l, b, a);
    }
    assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]) is Refused) by {
        if b[i] is Refused {
            let p = lemma_place(a, b, i);
            assert(a[p] is Refused);
        }
    }
    let n = choose|n: int| 0 <= n <= a.len() && !must_close(h, cfg, l, #[trigger] a.take(n)) && !closed_by_them(h, a.take(n)) && at_once(a.push(x), n);
    let k = lemma_cut(a, b, n);
    assert(at_once(b.push(y), k)) by {
        let (c, d) = (a.push(x), b.push(y));
        assert(c.drop_last() =~= a && d.drop_last() =~= b);
        assert(c.take(n) =~= a.take(n) && d.take(k) =~= b.take(k));
        lemma_once_same(c, d, n, k);
    }
    let (p, q) = (a.take(n), b.take(k));
    assert(starts(p) && starts(q));
    lemma_turn(l, m, p, q);
    if must_close(h, cfg, m, q) {
        lemma_must_shut(h, cfg, m, l, q, p);
    }
    if closed_by_them(h, q) {
        lemma_them_same(h, cfg, m, l, q, p);
    }
    assert(!must_close(h, cfg, m, b.take(k)));
}

/// The same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_up_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        refused_up(h, cfg, l),
    ensures
        refused_up(h, cfg, m),
{
    hide(still_up);
    assert forall|i: int| 0 <= i < m.acts.len() && (#[trigger] m.acts[i]) is Refused implies still_up(h, cfg, m, m.acts.take(i), m.acts[i])
        && !keys_gone(h, cfg, m, m.acts.take(i), m.acts[i]->Refused_p.kind) by {
        let n = lemma_at(l, m, i);
        assert(l.acts[n] is Refused);
        let k = m.acts[i]->Refused_p.kind;
        assert(still_up(h, cfg, l, l.acts.take(n), l.acts[n]) && !keys_gone(h, cfg, l, l.acts.take(n), l.acts[n]->Refused_p.kind)) by {
            reveal(refused_up);
        }
        lemma_still_same(h, cfg, l, m, l.acts.take(n), m.acts.take(i), l.acts[n], m.acts[i]);
        reveal(keys_gone);
        if discarded(h, cfg, m, m.acts.take(i), k) {
            crate::live_rx::lemma_blind_gone(h, cfg, l, m, l.acts.take(n), m.acts.take(i), k);
        }
    }
    reveal(refused_up);
}

} // verus!

//! What a life read before its first clock read, HTTP/3 took for good too (`early.rs` has the reads after a clock read): a GOAWAY is sent
//! only in a turn whose clock was read after the stop (`theorem::stop_read`), and every connection has ticked by then. So a connection
//! that sent one began to read each request it did not accept after a clock read after the stop (`late_only`), and needs none of it
//! (`master::unneeded`; RFC 9114 §5.2).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::early::*;
use crate::exact::*;
use crate::h3_run::*;
use crate::h3_told::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::told::h3s_told_kept;

verus! {

/// Something of stream `id` was read before the first clock read.
pub open spec fn read_unclocked(a: Seq<Act>, id: u64) -> bool {
    exists|n: int| 0 <= n <= a.len() && last_tick(#[trigger] a.take(n)) is None && h3_read(a.take(n), id).0 > 0
}

/// A connection that sent a GOAWAY has ticked, and took each request read before that.
#[verifier::opaque]
pub open spec fn taken_first(a: Seq<Act>, q: SpecQuicServer) -> bool {
    q.h3s.h3.v_goaways().len() > 0 ==> last_tick(a) is Some && forall|id: u64| id % 4 == 0 && read_unclocked(a, id) ==> #[trigger] took(q.h3s, id)
}

/// Once ticked, always ticked.
pub proof fn lemma_ticked_on(a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        last_tick(a.take(n)) is Some,
    ensures
        last_tick(a) is Some,
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        assert(a.drop_last().take(n) =~= a.take(n));
        lemma_ticked_on(a.drop_last(), n);
    }
}

/// Over a step of the connection, in which its life did more.
#[verifier::spinoff_prover]
proof fn lemma_first_step(h: Seq<Ev>, h1: Seq<Ev>, l: Life, m: Life, p: SpecQuicServer, q: SpecQuicServer)
    requires
        taken_first(l.acts, p),
        taken_early(h, l, p),
        reads_well(h1, l.acts),
        l.acts.is_prefix_of(m.acts),
        h3s_told_kept(p.h3s, q.h3s),
        q.h3s.h3.v_goaways().len() > 0 && p.h3s.h3.v_goaways().len() == 0 ==> conn_open(p) && last_tick(l.acts) is Some,
    ensures
        taken_first(m.acts, q),
{
    let (a, b) = (l.acts, m.acts);
    if q.h3s.h3.v_goaways().len() > 0 {
        assert(last_tick(a) is Some) by { reveal(taken_first) }
        assert(b.take(a.len() as int) =~= a);
        lemma_ticked_on(b, a.len() as int);
        assert forall|id: u64| id % 4 == 0 && read_unclocked(b, id) implies #[trigger] took(q.h3s, id) by {
            let n = choose|n: int| 0 <= n <= b.len() && last_tick(#[trigger] b.take(n)) is None && h3_read(b.take(n), id).0 > 0;
            if n >= a.len() {
                assert(b.take(n).take(a.len() as int) =~= a);
                lemma_ticked_on(b.take(n), a.len() as int);
            }
            assert(a.take(n) =~= b.take(n));
            assert(read_unclocked(a, id));
            lemma_read_later(h1, a, n, id);
            assert(took(p.h3s, id)) by {
                reveal(taken_first);
                reveal(taken_early);
            }
        }
    }
    reveal(taken_first);
}

/// `taken_first` of every connection of a view.
#[verifier::opaque]
pub open spec fn all_first(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> taken_first(w.ls[w.who[c]].acts, s.slots[c].q)
}

/// The life has ticked, at the clock read after the stop.
proof fn lemma_stopped_ticked(s: SpecServer, w: World, j: int)
    requires
        world_ok(s, w),
        crate::heard_step::heard_ok(s, w),
        0 <= j < w.ls.len(),
        !over(w.ls[j]),
        stop_read(s.hist),
    ensures
        last_tick(w.ls[j].acts) is Some,
{
    crate::closed_h3::lemma_part_ticked(s, w, j);
    crate::came::lemma_tick_last(w.ls[j].acts);
}

#[verifier::spinoff_prover]
proof fn lemma_first_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, c: ConnId)
    requires
        all_first(old, w),
        all_early(h, old, w),
        crate::heard_step::heard_ok(old, w),
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        g.who.contains_key(c),
        old.slots.contains_key(c) ==> h3s_told_kept(old.slots[c].q.h3s, new.slots[c].q.h3s),
        new.slots[c].q.h3s.h3.v_goaways().len() > 0 ==> old.slots.contains_key(c) && (old.slots[c].q.h3s.h3.v_goaways().len() > 0 || conn_open(
            old.slots[c].q) && stop_read(old.hist)),
    ensures
        taken_first(g.ls[g.who[c]].acts, new.slots[c].q),
{
    let j = g.who[c];
    reveal(step_known);
    reveal(filled_from);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    lemma_who_on(w, w2, c);
    lemma_who_in(old, w, c);
    if w.who.contains_key(c) {
        lemma_before_well(old, w, j);
        assert(taken_early(h, w.ls[j], old.slots[c].q)) by {
            reveal(all_early);
        }
        assert(taken_first(w.ls[j].acts, old.slots[c].q)) by {
            reveal(all_first);
        }
        assert(life_grows(w.ls[j], g.ls[j]));
        if stop_read(old.hist) {
            lemma_stopped_ticked(old, w, j);
        }
        lemma_first_step(h, old.hist, w.ls[j], g.ls[j], old.slots[c].q, new.slots[c].q);
    } else {
        reveal(taken_first);
    }
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_first_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_first(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_first_upto(h, cfg, run, units, k - 1);
        lemma_early_upto(h, cfg, run, units, k - 1);
        lemma_step_known(h, cfg, run, units, k - 1);
        lemma_led_step(h, cfg, run, units, k - 1);
        lemma_led_heard(h, cfg, run, units, k - 1);
        let g = led_of(run, units, k).0;
        assert forall|c: ConnId| #[trigger] g.who.contains_key(c) implies taken_first(g.ls[g.who[c]].acts, run[k].slots[c].q) by {
            lemma_who_in(run[k], g, c);
            lemma_unit_told(h, cfg, run, units, k - 1, c);
            lemma_first_slot(h, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, g, c);
        }
    }
    reveal(all_first);
}

/// Whenever something of stream `id` had been read, the clock had been read after the stop.
#[verifier::opaque]
pub open spec fn late_only(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    forall|n: int| 0 <= n <= a.len() && h3_read(#[trigger] a.take(n), id).0 > 0 ==> (last_tick(a.take(n)) matches Some(t) && stopped(h, t))
}

/// So it is of every request a connection rejects.
pub proof fn lemma_rejected_late(h: Seq<Ev>, l: Life, q: SpecQuicServer, id: u64)
    requires
        taken_early(h, l, q),
        taken_first(l.acts, q),
        q.h3s.h3.v_goaways().len() > 0,
        id % 4 == 0,
        !took(q.h3s, id),
    ensures
        late_only(h, l.acts, id),
{
    let a = l.acts;
    reveal(taken_early);
    reveal(taken_first);
    assert(!read_before_stop(h, a, id) && !read_unclocked(a, id));
    reveal(late_only);
}

} // verus!

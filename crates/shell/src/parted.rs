//! What the GOAWAYs a life sent promise its client (`master::goaways_past`, RFC 9114 §5.2): each names a request stream past every one
//! answered. At every view it holds of the connections there (`theorem::goaways_ok`); a life whose connection is gone wrote its last.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::goaway::past_answered;
use crate::issued::IdPlaces;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use h3::api::h3_ctrl_ok;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use h3::codes::FRAME_GOAWAY;
#[cfg(verus_keep_ghost)]
use h3::frame::*;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// The bytes name the GOAWAYs
// =====================================================================================================================

/// The first frame first.
#[verifier::spinoff_prover]
proof fn lemma_goaway_first(g: Seq<u64>)
    requires
        g.len() > 0,
    ensures
        goaway_frames(g) == spec_frame_bytes(FRAME_GOAWAY, spec_varint(g[0])) + goaway_frames(g.skip(1)),
    decreases g.len(),
{
    hide(spec_frame_bytes);
    let f = spec_frame_bytes(FRAME_GOAWAY, spec_varint(g[0]));
    if g.len() == 1 {
        assert(g.drop_last() =~= Seq::<u64>::empty());
        assert(g.skip(1) =~= Seq::<u64>::empty());
        assert(goaway_frames(g) =~= f + goaway_frames(g.skip(1)));
    } else {
        let d = g.drop_last();
        lemma_goaway_first(d);
        assert(d.skip(1) =~= g.skip(1).drop_last());
        assert(goaway_frames(g) =~= f + goaway_frames(g.skip(1)));
    }
}

/// The first GOAWAY, and what follows it, are told by the bytes.
#[verifier::spinoff_prover]
proof fn lemma_same_first(v: u64, x: Seq<u8>, w: u64, y: Seq<u8>)
    requires
        v <= VARINT_MAX,
        w <= VARINT_MAX,
        spec_frame_bytes(FRAME_GOAWAY, spec_varint(v)) + x == spec_frame_bytes(FRAME_GOAWAY, spec_varint(w)) + y,
    ensures
        v == w,
        x == y,
{
    hide(spec_frame_bytes);
    hide(rfc_frame_header);
    lemma_goaway_head(v, x);
    lemma_goaway_head(w, y);
    lemma_varint_one(v, w);
    let f = spec_frame_bytes(FRAME_GOAWAY, spec_varint(v));
    assert((f + x).skip(f.len() as int) =~= x);
    assert((f + y).skip(f.len() as int) =~= y);
}

/// GOAWAYs of varints are told by their bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_same_goaways(a: Seq<u64>, b: Seq<u64>)
    requires
        varints(a),
        varints(b),
        goaway_frames(a) == goaway_frames(b),
    ensures
        a == b,
    decreases a.len() + b.len(),
{
    hide(spec_frame_bytes);
    hide(rfc_frame_header);
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() == 0 {
        lemma_goaway_first(b);
        lemma_goaway_head(b[0], goaway_frames(b.skip(1)));
    } else if b.len() == 0 {
        lemma_goaway_first(a);
        lemma_goaway_head(a[0], goaway_frames(a.skip(1)));
    } else {
        lemma_same_rest(a, b);
        lemma_same_goaways(a.skip(1), b.skip(1));
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_same_rest(a: Seq<u64>, b: Seq<u64>)
    requires
        varints(a),
        varints(b),
        a.len() > 0 && b.len() > 0,
        goaway_frames(a) == goaway_frames(b),
    ensures
        a[0] == b[0],
        goaway_frames(a.skip(1)) == goaway_frames(b.skip(1)),
{
    hide(goaway_frames);
    lemma_goaway_first(a);
    lemma_goaway_first(b);
    lemma_same_first(a[0], goaway_frames(a.skip(1)), b[0], goaway_frames(b.skip(1)));
}

/// The first frame's payload, read from the bytes.
proof fn lemma_goaway_head(v: u64, rest: Seq<u8>)
    requires
        v <= VARINT_MAX,
    ensures
        ({
            let b = spec_frame_bytes(FRAME_GOAWAY, spec_varint(v)) + rest;
            &&& b.len() > 0
            &&& rfc_frame_header(b) matches Some((h, _, n)) && b.subrange(h as int, h + n) == spec_varint(v)
        }),
{
    theorem_serialize_matches_rfc(v);
    lemma_frame_bytes_roundtrip(FRAME_GOAWAY, spec_varint(v), rest);
    lemma_frame_header_bounds(spec_frame_bytes(FRAME_GOAWAY, spec_varint(v)) + rest);
}

/// h3's GOAWAYs name varints.
proof fn lemma_ctrl_varints(v: h3::api_spec::h3_view::SpecH3)
    requires
        h3_ctrl_ok(v),
    ensures
        varints(v.v_goaways()),
{
    reveal(h3_ctrl_ok);
    let g = v.v_goaways();
    assert forall|i: int| 0 <= i < g.len() implies #[trigger] g[i] <= VARINT_MAX by {
        let b = spec_varint(g[i]);
        assert(rfc_frame_payload(FRAME_GOAWAY, b) == Ok::<SpecFrame, u64>(SpecFrame::Goaway(g[i])));
        theorem_matches_rfc(b);
        lemma_parse_bound::<false>(b);
    }
}

// =====================================================================================================================
// One life
// =====================================================================================================================

/// The GOAWAYs `gs` of life `l` are past every request it answered or, before the stop, read.
pub open spec fn past_these(h: Seq<Ev>, l: Life, gs: Seq<u64>) -> bool {
    &&& varints(gs) && l.out[3] == ctrl_preamble() + goaway_frames(gs)
    &&& forall|i: int, id: u64| #![trigger gs[i], l.out.contains_key(id)] 0 <= i < gs.len() ==> gs[i] % 4 == 0 && (id % 4 == 0
        && l.out.contains_key(id) ==> id < gs[i])
}

/// No act of `a` is a read of HTTP/3's: the lives of a run have none yet (`exact::act_of`; `cl-fed` adds them).
pub open spec fn unread(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Read)
}

#[verifier::opaque]
pub open spec fn parted(h: Seq<Ev>, l: Life) -> bool {
    &&& unread(l.acts)
    &&& l.out.contains_key(3) ==> exists|gs: Seq<u64>| #[trigger] past_these(h, l, gs)
}

proof fn lemma_unread(a: Seq<Act>, id: u64)
    requires
        unread(a),
    ensures
        h3_read(a, id) == (0nat, false),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(!(a[a.len() - 1] is Read));
        lemma_unread(a.drop_last(), id);
    }
}

/// `goaways_past`.
proof fn lemma_goaways_life(h: Seq<Ev>, l: Life)
    requires
        parted(h, l),
    ensures
        goaways_past(h, l),
{
    reveal(parted);
    if l.out.contains_key(3) {
        let g = choose|gs: Seq<u64>| #[trigger] past_these(h, l, gs);
        assert forall|gs: Seq<u64>, i: int, id: u64| #![trigger goaway_frames(gs), gs[i], l.out.contains_key(id)]
            l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && 0 <= i < gs.len() implies gs[i] % 4 == 0 && (id % 4 == 0
                && (l.out.contains_key(id) || read_before_stop(h, l.acts, id)) ==> id < gs[i]) by {
            let p = ctrl_preamble();
            assert((p + goaway_frames(gs)).skip(p.len() as int) =~= goaway_frames(gs));
            assert((p + goaway_frames(g)).skip(p.len() as int) =~= goaway_frames(g));
            lemma_same_goaways(gs, g);
            if read_before_stop(h, l.acts, id) {
                let n = choose|n: int| 0 <= n <= l.acts.len() && (last_tick(#[trigger] l.acts.take(n)) matches Some(t) && !stopped(h, t))
                    && h3_read(l.acts.take(n), id).0 > 0;
                lemma_unread(l.acts.take(n), id);
            }
        }
    }
}

/// Of a connection there.
proof fn lemma_parted_slot(h: Seq<Ev>, s: SpecServer, c: ConnId, l: Life)
    requires
        slots_held(s),
        slots_answered(s),
        s.slots.contains_key(c),
        past_answered(s.slots[c].q.h3s),
        l.out == out_of(s.slots[c].q),
        unread(l.acts),
    ensures
        parted(h, l),
{
    reveal(parted);
    let v = s.slots[c].q.h3s;
    if l.out.contains_key(3) {
        let g = v.h3.v_goaways();
        reveal(conn_replied);
        reveal(quic::api_spec::h3s_ensures::h3s_own_at);
        lemma_out_of(s.slots[c].q);
        lemma_ctrl_varints(v.h3);
        assert(past_these(h, l, g)) by {
            reveal(h3_ctrl_ok);
            assert(v.v_emitted(3) == (v.emitted)(3));
            assert forall|i: int, id: u64| #![trigger g[i], l.out.contains_key(id)] 0 <= i < g.len() implies g[i] % 4 == 0 && (id % 4 == 0
                && l.out.contains_key(id) ==> id < g[i]) by {
                if id % 4 == 0 && l.out.contains_key(id) {
                    assert(v.v_emitted(id).len() > 0);
                    assert(crate::goaway::past(v, id));
                }
            }
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

proof fn lemma_unread_more(l: Life, xs: Seq<Act>)
    requires
        unread(l.acts),
        unread(xs),
    ensures
        unread(more(l, xs).acts),
{
    let a = more(l, xs).acts;
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] is Read) by {
        if i < l.acts.len() {
            assert(a[i] == l.acts[i]);
        } else {
            assert(a[i] == xs[i - l.acts.len()]);
        }
    }
}

proof fn lemma_unread_log(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        unread(log_acts(log, n, k, at, r, m)),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_unread_log(log, n, k - 1, at, r, m);
    }
}

/// The acts of a unit are no reads.
#[verifier::spinoff_prover]
proof fn lemma_unread_unit(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        forall|j: int| 0 <= j < w.ls.len() ==> unread(#[trigger] w.ls[j].acts),
    ensures
        forall|j: int| 0 <= j < acts_next(old, u, new, w).ls.len() ==> unread(#[trigger] acts_next(old, u, new, w).ls[j].acts),
{
    reveal(acts_next);
    let w2 = acts_next(old, u, new, w);
    assert forall|j: int| 0 <= j < w2.ls.len() implies unread(#[trigger] w2.ls[j].acts) by {
        if j < w.ls.len() {
            let l = w.ls[j];
            assert(unread(l.acts));
            if w2.ls[j] != l {
                match u {
                    Unit::Observe { e } => {
                        lemma_unread_more(l, seq![Act::Tick { at: old.hist.len() as int }]);
                    },
                    Unit::Datagram { d, .. } => {
                        if let quic::route::SpecRoute::Existing(c) = quic::api_spec::conn_api::route_spec(old.route, d) {
                            let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
                            let (a, b) = (old.slots[c].q.log, new.slots[c].q.log);
                            lemma_unread_log(b, a.len() as int, b.len() as int, n, r, l.acts.len());
                            lemma_unread_more(l, heard_more(l, a, b, n, r));
                        }
                    },
                    Unit::Pump { .. } => {
                        let c = pumped(old, u, new).0;
                        let (n, r) = (stash_ix(old.hist, w.owner, w.who[c], old.slots[c].q), draw_ix(old.hist));
                        let (a, b) = (old.slots[c].q.log, new.slots[c].q.log);
                        lemma_unread_log(b, a.len() as int, b.len() as int, n, r, l.acts.len());
                        lemma_unread_more(l, heard_more(l, a, b, n, r));
                    },
                    Unit::Transmit { slot, now } => {
                        let k = new.hist.len() - old.hist.len();
                        lemma_unread_more(
                            l,
                            sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, k, crate::sealed::unit_gens(old, slot, now, new)),
                        );
                    },
                    Unit::Slot { c } => {
                        lemma_unread_more(l, seq![Act::Gone { at: old.hist.len() as int }]);
                    },
                    _ => {},
                }
            }
        } else if let Unit::Datagram { d, .. } = u {
            let c = new_slot(old, new);
            let q = new.slots[c].q;
            lemma_unread_log(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0);
        }
    }
}

/// The lives before the filling: one no slot leads was there, and wrote nothing more.
#[verifier::spinoff_prover]
proof fn lemma_out_kept(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    ensures
        0 <= j < acts_next(old, u, new, w).ls.len() && !led(acts_next(old, u, new, w), j) ==> j < w.ls.len() && acts_next(old, u, new, w).ls[j].out
            == w.ls[j].out,
{
    reveal(acts_next);
    let w2 = acts_next(old, u, new, w);
    if j >= w.ls.len() && 0 <= j < w2.ls.len() {
        let c = new_slot(old, new);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
    }
}

/// The filling adds what the connections there wrote.
#[verifier::spinoff_prover]
proof fn lemma_filled_in(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        0 <= j < led_next(old, u, new, at, r).0.ls.len(),
    ensures
        j < acts_next(old, u, new, r.0).ls.len(),
        led_next(old, u, new, at, r).0.ls[j].acts == acts_next(old, u, new, r.0).ls[j].acts,
        !led(led_next(old, u, new, at, r).0, j) ==> j < r.0.ls.len() && led_next(old, u, new, at, r).0.ls[j].out == r.0.ls[j].out,
{
    reveal(led_next);
    lemma_out_kept(old, u, new, r.0, j);
    let (m, f) = (acts_next(old, u, new, r.0), led_next(old, u, new, at, r).0);
    assert(f.who == m.who);
    if led(m, j) {
        let c = choose|c: ConnId| #[trigger] m.who.contains_key(c) && m.who[c] == j;
        assert(f.who.contains_key(c) && f.who[c] == j);
    }
}

proof fn lemma_wrote_outs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) ==> run[k].slots.contains_key(c) && led_of(run, units, k).0.ls[led_of(
            run,
            units,
            k,
        ).0.who[c]].out == out_of(run[k].slots[c].q),
{
    hide(server_ok_run);
    let r = led_of(run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(lives_at(run[k], drawn_to(run, units, k), r)) by {
        reveal(led_at);
    }
    assert(sends_told(run[k], r.0) && wrote(run[k], r.0));
    assert forall|c: ConnId| #[trigger] r.0.who.contains_key(c) implies run[k].slots.contains_key(c) by {
        assert(run[k].slots.dom().contains(c));
    }
}

/// What the run says of the connections of a view.
proof fn lemma_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        slots_held(run[k]),
        slots_answered(run[k]),
        forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) ==> past_answered(run[k].slots[c].q.h3s),
{
    reveal(crate::goaway::goaways_ok);
    reveal(requests_ok);
    reveal(answers_ok);
    assert(crate::goaway::slots_past(run[k]));
}

/// Every life of `ls` is `parted`.
#[verifier::opaque]
spec fn all_parted(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> parted(h, #[trigger] ls[j])
}

#[verifier::spinoff_prover]
proof fn lemma_unread_one(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        all_parted(h, w.ls),
        0 <= j < acts_next(old, u, new, w).ls.len(),
    ensures
        unread(acts_next(old, u, new, w).ls[j].acts),
{
    assert forall|i: int| 0 <= i < w.ls.len() implies unread(#[trigger] w.ls[i].acts) by {
        reveal(all_parted);
        assert(parted(h, w.ls[i]));
        reveal(parted);
    }
    lemma_unread_unit(old, u, new, w);
}

/// One unit, on one life.
#[verifier::spinoff_prover]
proof fn lemma_parted_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        all_parted(h, r.0.ls),
        0 <= j < led_next(old, u, new, at, r).0.ls.len(),
        slots_held(new),
        slots_answered(new),
        forall|c: ConnId| #[trigger] new.slots.contains_key(c) ==> past_answered(new.slots[c].q.h3s),
        forall|c: ConnId| #[trigger] led_next(old, u, new, at, r).0.who.contains_key(c) ==> new.slots.contains_key(c) && led_next(
            old,
            u,
            new,
            at,
            r,
        ).0.ls[led_next(old, u, new, at, r).0.who[c]].out == out_of(new.slots[c].q),
    ensures
        parted(h, led_next(old, u, new, at, r).0.ls[j]),
{
    hide(slots_held);
    hide(slots_answered);
    hide(past_answered);
    let (w, w2) = (r.0, led_next(old, u, new, at, r).0);
    lemma_filled_in(old, u, new, at, r, j);
    lemma_unread_one(h, old, u, new, w, j);
    if led(w2, j) {
        let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
        lemma_parted_slot(h, new, c, w2.ls[j]);
    } else {
        reveal(all_parted);
        assert(parted(h, w.ls[j]));
        lemma_parted_kept(h, w.ls[j], w2.ls[j]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_parted_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run.len() == units.len() + 1,
        0 <= k <= units.len(),
    ensures
        all_parted(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let (r, r2) = (led_of(run, units, k - 1), led_of(run, units, k));
        let at = place_of(run, units, k - 1);
        lemma_parted_upto(h, cfg, run, units, k - 1);
        lemma_view(h, cfg, run, units, k);
        lemma_wrote_outs(h, cfg, run, units, k);
        assert(r2 == led_next(run[k - 1], units[k - 1], run[k], at, r));
        assert(all_parted(h, r2.0.ls)) by {
            assert forall|j: int| 0 <= j < r2.0.ls.len() implies parted(h, #[trigger] r2.0.ls[j]) by {
                lemma_parted_unit(h, run[k - 1], units[k - 1], run[k], at, r, j);
            }
            reveal(all_parted);
        }
    } else {
        reveal(all_parted);
    }
}

proof fn lemma_parted_kept(h: Seq<Ev>, l: Life, m: Life)
    requires
        parted(h, l),
        m.out == l.out,
        unread(m.acts),
    ensures
        parted(h, m),
{
    reveal(parted);
    if l.out.contains_key(3) {
        let gs = choose|gs: Seq<u64>| #[trigger] past_these(h, l, gs);
        assert(past_these(h, m, gs));
    }
}

/// `goaways_past`, of every life of the run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_goaways(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        goaways_past(h, ls[j]),
{
    hide(server_ok_run);
    lemma_parted_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    assert(parted(h, ls[j])) by {
        reveal(all_parted);
    }
    lemma_goaways_life(h, ls[j]);
}

} // verus!

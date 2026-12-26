//! What the GOAWAYs a life sent promise its client (`master::goaways_ok`, RFC 9114 §5.2): each names a request stream past every one
//! answered or, before the operator asked for the stop, read (`early.rs`). At every view it holds of the connections there; a life whose
//! connection is gone wrote its last.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::early::*;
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

/// So are the first of them by the first bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_first_goaways(a: Seq<u64>, b: Seq<u64>)
    requires
        varints(a),
        varints(b),
        goaway_frames(a).is_prefix_of(goaway_frames(b)),
    ensures
        a.is_prefix_of(b),
    decreases a.len(),
{
    hide(spec_frame_bytes);
    hide(rfc_frame_header);
    if a.len() == 0 {
        assert(a =~= b.take(0));
    } else {
        lemma_goaway_first(a);
        lemma_goaway_head(a[0], goaway_frames(a.skip(1)));
        if b.len() > 0 {
            lemma_goaway_first(b);
            let (fa, fb) = (goaway_frames(a), goaway_frames(b));
            let rest = fb.skip(fa.len() as int);
            let x = goaway_frames(a.skip(1)) + rest;
            let f0 = spec_frame_bytes(FRAME_GOAWAY, spec_varint(a[0]));
            assert(fa == f0 + goaway_frames(a.skip(1)));
            assert(fb =~= fa + rest) by {
                assert(fa =~= fb.take(fa.len() as int));
            }
            assert(f0 + x =~= fa + rest);
            lemma_same_first(a[0], x, b[0], goaway_frames(b.skip(1)));
            assert(goaway_frames(a.skip(1)) =~= x.take(goaway_frames(a.skip(1)).len() as int));
            lemma_first_goaways(a.skip(1), b.skip(1));
            assert(a =~= b.take(a.len() as int)) by {
                assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                    if i > 0 {
                        assert(a.skip(1)[i - 1] == b.skip(1).take(a.len() - 1)[i - 1]);
                    }
                }
            }
        } else {
            assert(goaway_frames(b).len() == 0);
        }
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

/// If the bytes of `b` begin with those of `a`, `b` begins with `a`.
#[verifier::spinoff_prover]
pub proof fn lemma_first_goaways(a: Seq<u64>, b: Seq<u64>)
    requires
        varints(a),
        varints(b),
        goaway_frames(a).is_prefix_of(goaway_frames(b)),
    ensures
        a.is_prefix_of(b),
    decreases a.len(),
{
    hide(spec_frame_bytes);
    hide(rfc_frame_header);
    if a.len() > 0 {
        lemma_goaway_first(a);
        lemma_goaway_head(a[0], goaway_frames(a.skip(1)));
        assert(b.len() > 0);
        lemma_goaway_first(b);
        let (x, y) = (goaway_frames(a.skip(1)), goaway_frames(b.skip(1)));
        let f = spec_frame_bytes(FRAME_GOAWAY, spec_varint(a[0]));
        let z = goaway_frames(b).skip(goaway_frames(a).len() as int);
        assert(goaway_frames(a) + z =~= goaway_frames(b)) by {
            assert(goaway_frames(a) =~= goaway_frames(b).take(goaway_frames(a).len() as int));
        }
        assert(f + (x + z) =~= goaway_frames(a) + z);
        lemma_same_first(a[0], x + z, b[0], y);
        assert(x =~= y.take(x.len() as int));
        lemma_first_goaways(a.skip(1), b.skip(1));
        assert(a =~= b.take(a.len() as int)) by {
            assert forall|i: int| 0 < i < a.len() implies a[i] == b[i] by {
                assert(a.skip(1)[i - 1] == b.skip(1).take(a.len() - 1)[i - 1]);
            }
        }
    }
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
pub proof fn lemma_ctrl_varints(v: h3::api_spec::h3_view::SpecH3)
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
    &&& forall|i: int, id: u64| 0 <= i < gs.len() ==> #[trigger] past_one(h, l, gs[i], id)
}

/// The GOAWAY `g` is past request `id`, if `l` answered it or read it before the stop.
pub open spec fn past_one(h: Seq<Ev>, l: Life, g: u64, id: u64) -> bool {
    g % 4 == 0 && (id % 4 == 0 && (l.out.contains_key(id) || read_before_stop(h, l.acts, id)) ==> id < g)
}

#[verifier::opaque]
pub open spec fn parted(h: Seq<Ev>, l: Life) -> bool {
    l.out.contains_key(3) ==> exists|gs: Seq<u64>| #[trigger] past_these(h, l, gs)
}

/// Two lists of GOAWAYs after one preamble are one list.
#[verifier::spinoff_prover]
proof fn lemma_one_list(p: Seq<u8>, a: Seq<u64>, b: Seq<u64>)
    requires
        varints(a),
        varints(b),
        p + goaway_frames(a) == p + goaway_frames(b),
    ensures
        a == b,
{
    hide(goaway_frames);
    hide(varints);
    assert((p + goaway_frames(a)).skip(p.len() as int) =~= goaway_frames(a));
    assert((p + goaway_frames(b)).skip(p.len() as int) =~= goaway_frames(b));
    lemma_same_goaways(a, b);
}

/// `goaways_ok`.
#[verifier::spinoff_prover]
proof fn lemma_goaways_life(h: Seq<Ev>, l: Life)
    requires
        parted(h, l),
    ensures
        goaways_ok(h, l),
{
    // the list that `parted` names is any list the stream holds: what a frame is, and what was read, is not asked here
    hide(goaway_frames);
    hide(ctrl_preamble);
    hide(read_before_stop);
    hide(varints);
    reveal(parted);
    if l.out.contains_key(3) {
        let g = choose|gs: Seq<u64>| #[trigger] past_these(h, l, gs);
        assert forall|gs: Seq<u64>, i: int, id: u64| #![trigger goaway_frames(gs), gs[i], l.out.contains_key(id)]
            l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && 0 <= i < gs.len() implies gs[i] % 4 == 0 && (id % 4 == 0
                && (l.out.contains_key(id) || read_before_stop(h, l.acts, id)) ==> id < gs[i]) by {
            lemma_one_list(ctrl_preamble(), gs, g);
            assert(past_one(h, l, g[i], id));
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
        taken_early(h, l, s.slots[c].q),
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
            assert forall|i: int, id: u64| 0 <= i < g.len() implies #[trigger] past_one(h, l, g[i], id) by {
                if id % 4 == 0 && l.out.contains_key(id) {
                    assert(v.v_emitted(id).len() > 0);
                    assert(crate::goaway::past(v, id));
                } else if id % 4 == 0 && read_before_stop(h, l.acts, id) {
                    assert(took(v, id)) by {
                        reveal(taken_early);
                    }
                    crate::goaway::lemma_accepted_past(v, id);
                }
            }
        }
    }
}

/// Life `l` wrote the GOAWAYs `g`, and nothing else after its SETTINGS, on our control stream.
pub open spec fn wrote_these(l: Life, g: Seq<u64>) -> bool {
    l.out.contains_key(3) && l.out[3] == ctrl_preamble() + goaway_frames(g) && varints(g)
}

/// What `l` wrote on our control stream is the start of what `m` did, which is GOAWAYs.
pub open spec fn wrote_on(l: Life, m: Life) -> bool {
    l.out.contains_key(3) ==> m.out.contains_key(3) && l.out[3].is_prefix_of(m.out[3]) && exists|g: Seq<u64>| #[trigger] wrote_these(m, g)
}

pub proof fn lemma_parted_wrote(h: Seq<Ev>, l: Life)
    requires
        parted(h, l),
    ensures
        wrote_on(l, l),
{
    reveal(parted);
    if l.out.contains_key(3) {
        let g = choose|gs: Seq<u64>| #[trigger] past_these(h, l, gs);
        assert(wrote_these(l, g));
    }
}

/// The GOAWAYs of a connection's HTTP/3 are what its life wrote.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_wrote(s: SpecServer, c: ConnId, l: Life)
    requires
        slots_held(s),
        slots_answered(s),
        s.slots.contains_key(c),
        l.out == out_of(s.slots[c].q),
        s.slots[c].q.h3s.h3.v_goaways().len() > 0,
    ensures
        wrote_these(l, s.slots[c].q.h3s.h3.v_goaways()),
{
    let v = s.slots[c].q.h3s;
    lemma_out_of(s.slots[c].q);
    lemma_ctrl_varints(v.h3);
    assert((v.emitted)(3) == v.h3.v_ctrl_bytes()) by {
        reveal(conn_replied);
        reveal(quic::api_spec::h3s_ensures::h3s_own_at);
        assert(v.v_emitted(3) == (v.emitted)(3));
    }
    assert((v.emitted)(3).len() > 0 && (v.emitted)(3) == ctrl_preamble() + goaway_frames(v.h3.v_goaways())) by {
        reveal(h3_ctrl_ok);
    }
    assert(l.out.contains_key(3));
}

/// A request that the last GOAWAY of `g` turns away is turned away by one of `m`'s.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_out(l: Life, m: Life, g: Seq<u64>, id: u64)
    requires
        wrote_these(l, g),
        wrote_on(l, m),
        g.len() > 0,
        g.last() <= id,
    ensures
        kept_out_by(m, id),
{
    let b = choose|b: Seq<u64>| #[trigger] wrote_these(m, b);
    let p = ctrl_preamble();
    assert(goaway_frames(g) =~= goaway_frames(b).take(goaway_frames(g).len() as int)) by {
        assert((p + goaway_frames(g)).skip(p.len() as int) =~= goaway_frames(g));
        assert((p + goaway_frames(b)).skip(p.len() as int) =~= goaway_frames(b));
        assert((p + goaway_frames(b)).take((p + goaway_frames(g)).len() as int) =~= p + goaway_frames(b).take(goaway_frames(g).len() as int));
    }
    lemma_first_goaways(g, b);
    assert(b[g.len() - 1] == g.last());
    assert(m.out[3] == ctrl_preamble() + goaway_frames(b));
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// `b` are the acts `a`, or the state gone after them.
pub open spec fn stayed(a: Seq<Act>, b: Seq<Act>) -> bool {
    b == a || exists|at: int| b == a.push(#[trigger] gone_act(at))
}

pub open spec fn gone_act(at: int) -> Act {
    Act::Gone { at }
}

proof fn lemma_stayed_read(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        stayed(a, b),
        read_before_stop(h, b, id),
    ensures
        read_before_stop(h, a, id),
{
    if b != a {
        let n = choose|n: int| 0 <= n <= b.len() && (last_tick(#[trigger] b.take(n)) matches Some(t) && !stopped(h, t)) && h3_read(b.take(n), id).0 > 0;
        if n <= a.len() {
            assert(a.take(n) =~= b.take(n));
        } else {
            assert(b.take(n).drop_last() =~= a.take(a.len() as int));
            assert(b.take(n).last() is Gone);
            assert(last_tick(a.take(a.len() as int)) == last_tick(b.take(n)));
        }
    }
}

/// A life no slot leads after a unit did nothing in it, but for its state being gone.
#[verifier::spinoff_prover]
pub proof fn lemma_left_stays(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        0 <= j < w.ls.len(),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        !led(acts_next(old, u, new, w), j),
    ensures
        stayed(w.ls[j].acts, acts_next(old, u, new, w).ls[j].acts),
{
    let m = moved_next(old, u, new, w);
    assert(m.who == acts_next(old, u, new, w).who && m.ls.len() == acts_next(old, u, new, w).ls.len() && acts_next(old, u, new, w).ls[j] == m.ls[j]) by {
        reveal(acts_next);
        assert(m.who == acts_next(old, u, new, w).who);
        assert(led(m, j) == led(acts_next(old, u, new, w), j));
    }
    assert(!led(m, j));
    reveal(moved_next);
    match u {
        Unit::Observe { e } => {
            assert(m.who == w.who);
            assert(led(m, j) == led(w, j));
        },
        Unit::Datagram { .. } => {
            lemma_left_dgram(old, u, new, w, j);
        },
        Unit::Pump { .. } => {
            crate::fed_once::lemma_pumped(old, u, new);
            let c = pumped(old, u, new).0;
            assert(w.who.dom().contains(c));
            assert(m.who.contains_key(c) && w.who[c] != j);
        },
        Unit::Transmit { slot, now } => {
            assert(w.who.dom().contains(slot));
            assert(m.who.contains_key(slot) && w.who[slot] != j);
        },
        Unit::Slot { c } => {
            if m != w && w.who[c] == j {
                assert(m.ls[j].acts =~= w.ls[j].acts.push(gone_act(old.hist.len() as int)));
            }
        },
        _ => {},
    }
}

/// The datagram unit's half of `lemma_left_stays`.
#[verifier::spinoff_prover]
proof fn lemma_left_dgram(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        u is Datagram,
        world_ok(old, w),
        0 <= j < w.ls.len(),
        0 <= j < dgram_next(old, u, new, w).ls.len(),
        !led(dgram_next(old, u, new, w), j),
    ensures
        dgram_next(old, u, new, w).ls[j] == w.ls[j],
{
    let w2 = dgram_next(old, u, new, w);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    if let quic::route::SpecRoute::Existing(c) = quic::api_spec::conn_api::route_spec(old.route, d) {
        if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
            assert(w.who.dom().contains(c));
            assert(w2.who == w.who);
            assert(w2.who.contains_key(c));
            assert(w.who[c] != j);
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
    reveal(moved_next);
    let w2 = acts_next(old, u, new, w);
    if j >= w.ls.len() && 0 <= j < w2.ls.len() {
        let c = new_slot(old, new);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
    }
}

/// The filling adds what the connections there wrote.
#[verifier::spinoff_prover]
pub proof fn lemma_filled_in(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        0 <= j < led_next(old, u, new, at, r).0.ls.len(),
    ensures
        j < acts_next(old, u, new, r.0).ls.len(),
        led_next(old, u, new, at, r).0.ls[j].acts == acts_next(old, u, new, r.0).ls[j].acts,
        led(led_next(old, u, new, at, r).0, j) == led(acts_next(old, u, new, r.0), j),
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
    if led(f, j) {
        let c = choose|c: ConnId| #[trigger] f.who.contains_key(c) && f.who[c] == j;
        assert(m.who.contains_key(c) && m.who[c] == j);
    }
}

pub proof fn lemma_wrote_outs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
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
pub proof fn lemma_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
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

/// One unit, on a life that a slot leads after it.
#[verifier::spinoff_prover]
proof fn lemma_parted_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        parted(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_view(h, cfg, run, units, k);
    lemma_wrote_outs(h, cfg, run, units, k);
    lemma_early_upto(h, cfg, run, units, k);
    assert(taken_early(h, w.ls[w.who[c]], run[k].slots[c].q)) by {
        reveal(all_early);
    }
    lemma_parted_slot(h, run[k], c, w.ls[w.who[c]]);
}

/// And on one that none leads.
#[verifier::spinoff_prover]
proof fn lemma_parted_left(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        unit_ok(old, u, new),
        world_ok(old, r.0),
        all_parted(h, r.0.ls),
        0 <= j < led_next(old, u, new, at, r).0.ls.len(),
        !led(led_next(old, u, new, at, r).0, j),
    ensures
        parted(h, led_next(old, u, new, at, r).0.ls[j]),
{
    let (w, w2) = (r.0, led_next(old, u, new, at, r).0);
    lemma_filled_in(old, u, new, at, r, j);
    assert(parted(h, w.ls[j])) by {
        reveal(all_parted);
    }
    lemma_left_stays(old, u, new, w, j);
    lemma_parted_kept(h, w.ls[j], w2.ls[j]);
}

#[verifier::spinoff_prover]
proof fn lemma_parted_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        all_parted(h, led_of(run, units, k).0.ls),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        parted(h, led_of(run, units, k + 1).0.ls[j]),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    if led(r2.0, j) {
        let c = choose|c: ConnId| #[trigger] r2.0.who.contains_key(c) && r2.0.who[c] == j;
        lemma_parted_led(h, cfg, run, units, k + 1, c);
    } else {
        lemma_led_step(h, cfg, run, units, k);
        let at = place_of(run, units, k);
        assert(r2 == led_next(run[k], units[k], run[k + 1], at, r));
        lemma_parted_left(h, run[k], units[k], run[k + 1], at, r, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_parted_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_parted(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_parted_upto(h, cfg, run, units, k - 1);
        assert forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() implies parted(h, #[trigger] led_of(run, units, k).0.ls[j]) by {
            lemma_parted_unit(h, cfg, run, units, k - 1, j);
        }
    }
    reveal(all_parted);
}

proof fn lemma_past_kept(h: Seq<Ev>, l: Life, m: Life, gs: Seq<u64>)
    requires
        past_these(h, l, gs),
        m.out == l.out,
        stayed(l.acts, m.acts),
    ensures
        past_these(h, m, gs),
{
    assert forall|i: int, id: u64| 0 <= i < gs.len() implies #[trigger] past_one(h, m, gs[i], id) by {
        assert(past_one(h, l, gs[i], id));
        if read_before_stop(h, m.acts, id) {
            lemma_stayed_read(h, l.acts, m.acts, id);
        }
    }
}

proof fn lemma_parted_kept(h: Seq<Ev>, l: Life, m: Life)
    requires
        parted(h, l),
        m.out == l.out,
        stayed(l.acts, m.acts),
    ensures
        parted(h, m),
{
    reveal(parted);
    if l.out.contains_key(3) {
        let gs = choose|gs: Seq<u64>| #[trigger] past_these(h, l, gs);
        lemma_past_kept(h, l, m, gs);
        assert(past_these(h, m, gs));
    }
}

/// `parted`, of every life of the run.
#[verifier::spinoff_prover]
pub proof fn lemma_parted_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
    ensures
        parted(h, led_of(run, units, units.len() as int).0.ls[j]),
{
    assert(run_ok(h, cfg, run, units)) by { reveal(server_ok_run) }
    lemma_parted_upto(h, cfg, run, units, units.len() as int);
    reveal(all_parted);
}

/// `goaways_ok`, of every life of the run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_goaways(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        goaways_ok(h, ls[j]),
        wrote_on(ls[j], ls[j]),
{
    hide(server_ok_run);
    lemma_parted_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    assert(parted(h, ls[j])) by {
        reveal(all_parted);
    }
    lemma_goaways_life(h, ls[j]);
    lemma_parted_wrote(h, ls[j]);
}

} // verus!

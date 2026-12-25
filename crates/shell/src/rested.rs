//! The last three things `opened_ok` and `refused_ok` ask of a packet (`heard::taken_rest`), of every life: it came to a connection ID of
//! the life's (RFC 9000 §5.2), an Initial packet in a datagram of 1200 bytes and from the client's first ID (§14.1, §7.2), and no 1-RTT
//! packet under older keys than one before it with a lower number (RFC 9001 §6.4). At every view the connection's log has them
//! (`phases::keys_ok`, quictls `rest_ok`), and the life's acts are that log (`heard::told_by`). By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::all_came;
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::phases::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_view::SpecConn;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::odcid_of;
use quictls::api_spec::qs_rest::{all_in, all_rise, app_got, came_to, named_ok, pkt_of, rest_ok, rises};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::drawn::draws_of;
use quictls::glue::TlsCall;
use tls::config::SpecCertChain;

verus! {

// =====================================================================================================================
// The entries kept say what the log does
// =====================================================================================================================

/// `e` rises past every entry of `x`.
spec fn after_all(x: Seq<TlsCall>, e: TlsCall) -> bool {
    forall|i: int| 0 <= i < x.len() ==> rises(#[trigger] x[i], e)
}

proof fn lemma_came_norm(c: SpecConn, x: Seq<TlsCall>)
    requires
        quictls::api_spec::qs_rest::all_came(c, x),
    ensures
        quictls::api_spec::qs_rest::all_came(c, norm(x)),
    decreases x.len(),
{
    reveal(quictls::api_spec::qs_rest::all_came);
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        assert forall|i: int| 0 <= i < a.len() implies (pkt_of(#[trigger] a[i]) matches Some((d, _, p)) ==> came_to(c, d, p)) by {
            assert(a[i] == x[i]);
        }
        lemma_came_norm(c, a);
        assert(x[x.len() - 1] == e);
        assert(pkt_of(plain(e, seen_in(a, e))) == pkt_of(e));
    }
}

proof fn lemma_after_norm(x: Seq<TlsCall>, e: TlsCall, s: nat)
    requires
        after_all(x, e),
    ensures
        after_all(norm(x), plain(e, s)),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, y) = (x.drop_last(), x.last());
        assert forall|i: int| 0 <= i < a.len() implies rises(#[trigger] a[i], e) by {
            assert(a[i] == x[i]);
        }
        lemma_after_norm(a, e, s);
        assert(rises(x[x.len() - 1], e));
        assert(app_got(plain(y, seen_in(a, y))) == app_got(y));
        assert(pkt_of(plain(e, s)) == pkt_of(e));
    }
}

proof fn lemma_rise_norm(x: Seq<TlsCall>)
    requires
        all_rise(x),
    ensures
        all_rise(norm(x)),
    decreases x.len(),
{
    reveal(all_rise);
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        assert forall|i: int, j: int| 0 <= i < j < a.len() implies rises(#[trigger] a[i], #[trigger] a[j]) by {
            assert(rises(x[i], x[j]));
        }
        lemma_rise_norm(a);
        assert forall|i: int| 0 <= i < a.len() implies rises(#[trigger] a[i], e) by {
            assert(rises(x[i], x[x.len() - 1]));
        }
        lemma_after_norm(a, e, seen_in(a, e));
    }
}

// =====================================================================================================================
// One life
// =====================================================================================================================

/// The packet of act `x`, after the acts `a`, is as `taken_rest` has it.
pub open spec fn act_rested(h: Seq<Ev>, l: Life, a: Seq<Act>, x: Act) -> bool {
    match x {
        Act::Opened { at, gen, p, .. } => taken_rest(h, l, a, at, gen, p),
        Act::Refused { at, gen, p, .. } => taken_rest(h, l, a, at, gen, p),
        _ => true,
    }
}

/// `life_ok`'s part that asks for `taken_rest`: with `acts_heard`, every packet is `opened_ok` or `refused_ok` (`lemma_heard_rest`).
#[verifier::opaque]
pub open spec fn acts_rested(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> act_rested(h, l, l.acts.take(i), #[trigger] l.acts[i])
}

/// Each ID of `g` is one life `l` drew.
pub open spec fn all_issued(h: Seq<Ev>, l: Life, g: Seq<Seq<u8>>) -> bool {
    forall|x: Seq<u8>| #[trigger] g.contains(x) ==> issued_id(h, l, x)
}

/// Act `i` in the entries kept.
proof fn lemma_act_kept(h: Seq<Ev>, a: Seq<Act>, i: int) -> (n: int)
    requires
        acts_in(h, a),
        0 <= i < a.len(),
        a[i] is Opened || a[i] is Refused,
    ensures
        n == count(raw(h, a).take(i)),
        0 <= n < norm(raw(h, a)).len(),
        pkt_of(norm(raw(h, a))[n]) == pkt_of(raw1(h, a[i])),
        app_got(norm(raw(h, a))[n]) == app_got(raw1(h, a[i])),
{
    reveal(acts_in);
    let x = raw(h, a);
    assert(x[i] == raw1(h, a[i]));
    lemma_norm_here(x, i);
    lemma_norm_len(x);
    count(x.take(i)) as int
}

/// An act before another is an entry before the other's.
proof fn lemma_kept_before(h: Seq<Ev>, a: Seq<Act>, i: int, j: int)
    requires
        acts_in(h, a),
        0 <= i < j < a.len(),
        a[i] is Opened || a[i] is Refused,
    ensures
        count(raw(h, a).take(i)) < count(raw(h, a).take(j)),
{
    reveal(acts_in);
    let x = raw(h, a);
    assert(x[i] == raw1(h, a[i]));
    let y = x.take(j);
    assert(y[i] == x[i]);
    lemma_norm_here(y, i);
    assert(y.take(i) =~= x.take(i));
}

/// The life's acts, from its log.
#[verifier::spinoff_prover]
proof fn lemma_act_rested(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, i: int)
    requires
        told_by(h, cfg.chains, l, q.log),
        all_came(h, cfg, l),
        rest_ok(q),
        named_ok(q),
        all_issued(h, l, draws_of(q)),
        0 <= i < l.acts.len(),
    ensures
        act_rested(h, l, l.acts.take(i), l.acts[i]),
{
    let (a, c, y) = (l.acts, q.h3s.conn, norm(q.log));
    reveal(told_by);
    lemma_came_norm(c, q.log);
    lemma_rise_norm(q.log);
    if a[i] is Opened || a[i] is Refused {
        let n = lemma_act_kept(h, a, i);
        let (at, gen, p) = match a[i] {
            Act::Opened { at, gen, p, .. } => (at, gen, p),
            Act::Refused { at, gen, p, .. } => (at, gen, p),
            _ => arbitrary(),
        };
        assert(pkt_of(y[n]) == Some((ev_data(h[at]), gen, p)));
        assert(came_to(c, ev_data(h[at]), p)) by {
            reveal(quictls::api_spec::qs_rest::all_came);
        }
        let b = a.take(i);
        if p.kind is Initial && i > 0 {
            lemma_first_scid(h, cfg, l, q);
            assert(b[0] == a[0]);
        }
        if p.kind is OneRtt {
            assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]) matches Act::Opened { gen: m, p: z, .. } ==> z.kind is OneRtt && m > gen
                ==> p.pn < z.pn) by {
                if b[k] is Opened {
                    assert(b[k] == a[k]);
                    let m = lemma_act_kept(h, a, k);
                    lemma_kept_before(h, a, k, i);
                    assert(rises(y[m], y[n])) by {
                        reveal(all_rise);
                    }
                }
            }
        }
    }
}

/// The first packet came from the client's first ID.
proof fn lemma_first_scid(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, l, q.log),
        all_came(h, cfg, l),
        rest_ok(q),
    ensures
        l.acts.len() > 0,
        first_scid(l.acts) == q.h3s.conn.hs.ids@.client_scid,
{
    let (a, c, y) = (l.acts, q.h3s.conn, norm(q.log));
    lemma_came_norm(c, q.log);
    reveal(crate::came::all_came);
    assert(crate::came::came(h, cfg, l, a.take(0), a[0]));
    assert(a.take(0) =~= Seq::<Act>::empty());
    reveal(told_by);
    let n = lemma_act_kept(h, a, 0);
    reveal(quictls::api_spec::qs_rest::all_came);
    assert(pkt_of(y[n]) is Some);
}

/// The life of a slot at a view.
#[verifier::spinoff_prover]
proof fn lemma_rested_slot(h: Seq<Ev>, s: SpecServer, b: int, r: Led, c: ConnId)
    requires
        lives_at(s, b, r),
        s.hist.is_prefix_of(h),
        slots_installed(s),
        r.0.who.contains_key(c),
    ensures
        acts_rested(h, r.0.ls[r.0.who[c]]),
{
    let (w, q) = (r.0, s.slots[c].q);
    let l = w.ls[w.who[c]];
    assert(id_places_told(s, w, r.2, b) && world_ok(s, w) && heard_ok(s, w));
    assert(slot_told(s.hist, s.cfg, l, q) && life_told(s.hist, s.cfg, l)) by {
        reveal(heard_ok);
    }
    assert(w.who.dom().contains(c));
    assert(kp_rested(q));
    lemma_drawn_issued(h, s, b, r, c);
    assert(l.acts =~= l.acts.take(l.acts.len() as int));
    lemma_told_idle(s.hist, h, s.cfg.chains, l, l, q.log);
    assert(l.acts.len() > 0) by {
        reveal(crate::came::all_came);
    }
    crate::came::lemma_came_on(s.hist, h, s.cfg, l, l);
    reveal(acts_rested);
    assert forall|i: int| 0 <= i < l.acts.len() implies act_rested(h, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        lemma_act_rested(h, s.cfg, l, q, i);
    }
}

/// What a connection drew is what `l.ids` places.
#[verifier::spinoff_prover]
proof fn lemma_drawn_issued(h: Seq<Ev>, s: SpecServer, b: int, r: Led, c: ConnId)
    requires
        id_places_told(s, r.0, r.2, b),
        world_ok(s, r.0),
        s.hist.is_prefix_of(h),
        r.0.who.contains_key(c),
        named_ok(s.slots[c].q),
    ensures
        all_issued(h, r.0.ls[r.0.who[c]], draws_of(s.slots[c].q)),
{
    let (w, tk, g) = (r.0, r.2, draws_of(s.slots[c].q));
    let j = w.who[c];
    let l = w.ls[j];
    assert(l.ids == given_of(tk, j));
    assert(conn_ids(s.hist, tk, j, g));
    reveal(conn_ids);
    assert forall|x: Seq<u8>| #[trigger] g.contains(x) implies issued_id(h, l, x) by {
        let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
        let n = i as u64;
        assert(issued(tk, j, n as int));
        assert(l.ids.dom().contains(n));
        lemma_made_later(s.hist, h, x, (tk.loc)(j, i));
        let o = choose|o: int| #[trigger] drawn_at(h, h.len() as int, Use::Id, x, l.ids[n].0, o);
        assert(drawn_at(h, h.len() as int, Use::Id, x, l.ids[n].0, o));
    }
}

/// A life that took nothing more.
proof fn lemma_rested_kept(h: Seq<Ev>, l: Life, m: Life)
    requires
        acts_rested(h, l),
        m.odcid == l.odcid,
        l.ids.submap_of(m.ids),
        acts_idle(l.acts, m.acts),
    ensures
        acts_rested(h, m),
{
    reveal(acts_rested);
    let (a, b) = (l.acts, m.acts);
    assert forall|i: int| 0 <= i < b.len() implies act_rested(h, m, b.take(i), #[trigger] b[i]) by {
        if i < a.len() {
            assert(b.take(a.len() as int)[i] == a[i]);
            assert(b.take(i) =~= a.take(i));
            assert(act_rested(h, l, a.take(i), a[i]));
            if let Act::Opened { p, .. } | Act::Refused { p, .. } = a[i] {
                lemma_issued_on(h, l, m, p.dcid);
            }
        }
    }
}

proof fn lemma_issued_on(h: Seq<Ev>, l: Life, m: Life, x: Seq<u8>)
    requires
        l.ids.submap_of(m.ids),
    ensures
        issued_id(h, l, x) ==> issued_id(h, m, x),
{
    if issued_id(h, l, x) {
        let (n, o) = choose|n: u64, o: int| l.ids.contains_key(n) && #[trigger] drawn_at(h, h.len() as int, Use::Id, x, l.ids[n].0, o);
        assert(l.ids.dom().contains(n));
        assert(l.ids.contains_pair(n, l.ids[n]));
        assert(m.ids.contains_pair(n, l.ids[n]));
        assert(drawn_at(h, h.len() as int, Use::Id, x, m.ids[n].0, o));
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// The datagram unit's half of `lemma_left_idle`.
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
    if let SpecRoute::Existing(c) = quic::api_spec::conn_api::route_spec(old.route, d) {
        if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
            assert(w.who.dom().contains(c));
            assert(w2.who == w.who);
            assert(w2.who.contains_key(c));
            assert(w.who[c] != j);
        }
    }
}

/// A life no slot leads after a unit took nothing in it.
#[verifier::spinoff_prover]
proof fn lemma_left_idle(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        0 <= j < w.ls.len(),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        !led(acts_next(old, u, new, w), j),
    ensures
        acts_idle(w.ls[j].acts, acts_next(old, u, new, w).ls[j].acts),
{
    reveal(acts_next);
    let w2 = acts_next(old, u, new, w);
    let a = w.ls[j].acts;
    assert(a =~= a.take(a.len() as int));
    match u {
        Unit::Observe { e } => {
            assert((a + seq![Act::Tick { at: old.hist.len() as int }]).take(a.len() as int) =~= a);
        },
        Unit::Datagram { .. } => {
            lemma_left_dgram(old, u, new, w, j);
        },
        Unit::Pump { .. } => {
            crate::fed_once::lemma_pumped(old, u, new);
            let c = pumped(old, u, new).0;
            assert(w.who.dom().contains(c));
            assert(w2.who.contains_key(c) && w.who[c] != j);
        },
        Unit::Transmit { slot, now } => {
            let k = new.hist.len() - old.hist.len();
            let xs = sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, k, crate::sealed::unit_gens(old, slot, now, new));
            assert((a + xs).take(a.len() as int) =~= a);
        },
        Unit::Slot { c } => {
            assert((a + seq![Act::Gone { at: old.hist.len() as int }]).take(a.len() as int) =~= a);
        },
        _ => {},
    }
}

/// Every life of `ls` is `acts_rested`.
#[verifier::opaque]
spec fn all_rested(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> acts_rested(h, #[trigger] ls[j])
}

/// One unit, on one life.
#[verifier::spinoff_prover]
proof fn lemma_rested_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        all_rested(h, led_of(run, units, k).0.ls),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        acts_rested(h, led_of(run, units, k + 1).0.ls[j]),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, at) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    let (w, w2) = (r.0, r2.0);
    if led(w2, j) {
        let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
        lemma_view_rested(h, cfg, run, units, k + 1);
        lemma_rested_slot(h, new, drawn_to(run, units, k + 1), r2, c);
    } else {
        lemma_led_step(h, cfg, run, units, k);
        assert(r2 == led_next(old, u, new, at, r));
        crate::parted::lemma_filled_in(old, u, new, at, r, j);
        assert(!led(acts_next(old, u, new, w), j)) by {
            reveal(led_next);
        }
        lemma_left_idle(old, u, new, w, j);
        assert(life_grows(w.ls[j], w2.ls[j]));
        reveal(all_rested);
        lemma_rested_kept(h, w.ls[j], w2.ls[j]);
    }
}

/// What the run says of a view and its lives.
#[verifier::spinoff_prover]
proof fn lemma_view_rested(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_at(run[k], drawn_to(run, units, k), led_of(run, units, k)),
        run[k].hist.is_prefix_of(h),
        slots_installed(run[k]),
{
    assert(run.len() == units.len() + 1 && keys_ok(run));
    lemma_rested_at(run, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    reveal(led_at);
}

#[verifier::spinoff_prover]
proof fn lemma_rested_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_rested(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_rested_upto(h, cfg, run, units, k - 1);
        assert forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() implies acts_rested(h, #[trigger] led_of(run, units, k).0.ls[j]) by {
            lemma_rested_unit(h, cfg, run, units, k - 1, j);
        }
    }
    reveal(all_rested);
}

/// `acts_rested`, of every life of the run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_rested(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        acts_rested(h, ls[j]),
{
    hide(server_ok_run);
    lemma_rested_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    reveal(all_rested);
}

} // verus!

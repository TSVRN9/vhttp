//! A turn has at most one unit that opens packets (`fair::one_opener_a_turn`): what a life opens after a datagram's unit, it
//! opens after a later clock read, and so after `master::in_turn` of the datagram.

use vstd::prelude::*;

use crate::exact::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::opened::*;
use quic::api_spec::walk_gen::*;
use quic::conn::*;
use quic::cid::*;
use quic::header::*;
use quic::protect::*;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;

use crate::fair::*;
use crate::lives::*;
#[cfg(verus_keep_ghost)]
use crate::resets_left::lemma_clock_next;
use crate::heard::*;
use crate::lives::*;
use crate::master::*;
use crate::master::opened::*;
use crate::theorem::*;
use crate::wrote::*;

verus! {

/// Every packet that `l` opens from its act `e` on, it opens after a clock read that follows `h[at]`.
#[verifier::opaque]
pub open spec fn opens_after_clock(l: Life, at: int, e: int) -> bool {
    forall|i: int| e <= i < l.acts.len() && #[trigger] l.acts[i] is Opened ==> ticked_since(l, at, e, i)
}

/// Every packet of the acts `m`..`e` of `l` is one of the datagram `h[at]`, and its 1-RTT one is at its short header.
#[verifier::opaque]
pub open spec fn opens_here_alone(h: Seq<Ev>, l: Life, at: int, m: int, e: int) -> bool {
    forall|i: int| m <= i < e && #[trigger] l.acts[i] is Opened ==> l.acts[i]->Opened_at == at && (l.acts[i]->Opened_p.kind is OneRtt ==> short_at(
        ev_data(h[at]), l.acts[i]->Opened_off))
}

/// A 1-RTT packet that opened under a key of the life lies at a short header (RFC 9000 §17.3.1).
proof fn lemma_heard_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        acts_heard(h, cfg, l),
        0 <= i < l.acts.len(),
        l.acts[i] is Opened,
        l.acts[i]->Opened_p.kind is OneRtt,
    ensures
        short_at(ev_data(h[l.acts[i]->Opened_at]), l.acts[i]->Opened_off),
{
    reveal(acts_heard);
    if let Act::Opened { at, off, gen, seen, p } = l.acts[i] {
        let a = l.acts.take(i);
        assert(opened_heard(h, cfg, l, a, at, off, gen, seen, p));
        let d = ev_data(h[at]);
        let lg = largest_opened(a.take(seen as int), p.kind);
        let ks = Seq::new(3, |x: int| if x == space_idx(p.kind) { keys_of(h, cfg, l, a, p.kind, gen) } else { None });
        let lgs = Seq::new(3, |x: int| lg);
        assert(crate::master::opened::packet_at(d, off));
        assert(rfc_unprotect(d.skip(off as int), ks, lgs) matches Ok((Some(q), _)) && q == p);
        crate::opens_here::lemma_there(d, off);
        lemma_short_opened(d, off, ks, lgs, p);
    }
}

proof fn lemma_short_opened(d: Seq<u8>, off: nat, ks: Seq<Option<SpecKeyPair>>, lgs: Seq<Option<u64>>, p: SpecPlain)
    requires
        p.kind is OneRtt,
        quic::api_spec::opened::packet_at(d, off),
        rfc_unprotect(d.skip(off as int), ks, lgs) matches Ok((Some(q), _)) && q == p,
    ensures
        short_at(d, off),
{
    hide(quic::api_spec::opened::packet_at);
    assert(rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { .. }));
}

proof fn lemma_log_here(log: Seq<quictls::glue::TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() && #[trigger] log_acts(log, n, k, at, r, m)[i] is Opened ==> log_acts(log, n, k, at, r, m)[i]->Opened_at == at,
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_here(log, n, k - 1, at, r, m);
    }
}

/// A datagram's unit opens the packets of that datagram alone.
proof fn lemma_dgram_here(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        u is Datagram,
        world_ok(old, w),
        0 <= j < w.ls.len(),
    ensures
        ({
            let w2 = acts_next(old, u, new, w);
            j < w2.ls.len() && forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Opened ==> w2.ls[j].acts[i]->Opened_at
                == old.hist.len()
        }),
{
    reveal(acts_next);
    let v = moved_next(old, u, new, w);
    lemma_dgram_moved(old, u, new, w, j);
    let w2 = acts_next(old, u, new, w);
    assert(w2 == said_next(old, u, new, v));
    if led(v, j) {
        let p = conn_in(old, leader(v, j));
        let q = new.slots[leader(v, j)].q;
        let xs = said_acts(p, q, v.ls[j].acts, taken_up(old, u, new));
        lemma_said_opens_nothing(p, q, v.ls[j].acts, taken_up(old, u, new));
        assert(w2.ls[j] == more(v.ls[j], xs));
        assert forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Opened implies w2.ls[j].acts[i]->Opened_at == old.hist.len() by {
            if i >= v.ls[j].acts.len() {
                assert(w2.ls[j].acts[i] == xs[i - v.ls[j].acts.len()]);
            } else {
                assert(w2.ls[j].acts[i] == v.ls[j].acts[i]);
            }
        }
    } else {
        assert(w2.ls[j] == v.ls[j]);
    }
}

proof fn lemma_dgram_moved(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        u is Datagram,
        world_ok(old, w),
        0 <= j < w.ls.len(),
    ensures
        ({
            let v = moved_next(old, u, new, w);
            &&& j < v.ls.len()
            &&& w.ls[j].acts.len() <= v.ls[j].acts.len()
            &&& forall|i: int| w.ls[j].acts.len() <= i < v.ls[j].acts.len() && #[trigger] v.ls[j].acts[i] is Opened ==> v.ls[j].acts[i]->Opened_at == old.hist.len()
        }),
{
    reveal(moved_next);
    let v = moved_next(old, u, new, w);
    assert(v == dgram_next(old, u, new, w));
    let d = u->Datagram_d;
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    if let quic::route::SpecRoute::Existing(c) = quic::api_spec::conn_api::route_spec(old.route, d) {
        if v != w && old.slots.contains_key(c) && w.who.contains_key(c) && w.who[c] == j {
            let (a, b) = (old.slots[c].q.log, new.slots[c].q.log);
            let xs = heard_more(w.ls[j], a, b, n, r);
            lemma_log_here(b, a.len() as int, b.len() as int, n, r, w.ls[j].acts.len());
            if v == heard_next(old, new, w, c, n, r) {
                assert(v.ls[j] == more(w.ls[j], xs));
                assert forall|i: int| w.ls[j].acts.len() <= i < v.ls[j].acts.len() && #[trigger] v.ls[j].acts[i] is Opened implies v.ls[j].acts[i]->Opened_at == old.hist.len() by {
                    assert(v.ls[j].acts[i] == xs[i - w.ls[j].acts.len()]);
                }
            }
        }
    }
}

/// A clock read after `h[at]` is among the acts `e`..`i` of `l`.
pub open spec fn ticked_since(l: Life, at: int, e: int, i: int) -> bool {
    exists|t: int| e <= t < i && ((#[trigger] l.acts[t]) matches Act::Tick { at: b } && at < b)
}

/// A unit that opens nothing adds no packet to a life.
proof fn lemma_quiet_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        !opens_acts(u),
        world_ok(old, w),
        0 <= j < w.ls.len(),
    ensures
        ({
            let w2 = acts_next(old, u, new, w);
            j < w2.ls.len() && forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[i]) is Opened)
        }),
{
    reveal(acts_next);
    let v = moved_next(old, u, new, w);
    lemma_moved_quiet(old, u, new, w, j);
    let w2 = acts_next(old, u, new, w);
    if !(u is Transmit || u is Observe) {
        assert(w2 == said_next(old, u, new, v));
        assert(w2.ls.len() == v.ls.len());
        if led(v, j) {
            let p = conn_in(old, leader(v, j));
            let q = new.slots[leader(v, j)].q;
            let xs = said_acts(p, q, v.ls[j].acts, taken_up(old, u, new));
            lemma_said_opens_nothing(p, q, v.ls[j].acts, taken_up(old, u, new));
            assert(w2.ls[j] == more(v.ls[j], xs));
            assert forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() implies !((#[trigger] w2.ls[j].acts[i]) is Opened) by {
                if i >= v.ls[j].acts.len() {
                    assert(w2.ls[j].acts[i] == xs[i - v.ls[j].acts.len()]);
                } else {
                    assert(w2.ls[j].acts[i] == v.ls[j].acts[i]);
                }
            }
        } else {
            assert(w2.ls[j] == v.ls[j]);
        }
    } else {
        assert(w2 == v);
    }
}

proof fn lemma_moved_quiet(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        !opens_acts(u),
        world_ok(old, w),
        0 <= j < w.ls.len(),
    ensures
        ({
            let v = moved_next(old, u, new, w);
            &&& v.ls.len() == w.ls.len()
            &&& w.ls[j].acts.len() <= v.ls[j].acts.len()
            &&& forall|i: int| w.ls[j].acts.len() <= i < v.ls[j].acts.len() ==> !((#[trigger] v.ls[j].acts[i]) is Opened)
        }),
{
    reveal(moved_next);
}

proof fn lemma_said_opens_nothing(p: Option<quictls::api_spec::qs_view::SpecQuicServer>, q: quictls::api_spec::qs_view::SpecQuicServer, a: Seq<Act>, at: Option<(int, Seq<u8>)>)
    ensures
        forall|i: int| 0 <= i < said_acts(p, q, a, at).len() ==> !((#[trigger] said_acts(p, q, a, at)[i]) is Opened),
{
    lemma_reads_open_nothing(read_now(q), a, all_ids());
    lemma_reads_open_nothing(read_last(p, q), a, all_ids());
    lemma_replies_open_nothing(q, a, all_ids());
}

proof fn lemma_reads_open_nothing(t: ReadTo, a: Seq<Act>, x: int)
    ensures
        forall|i: int| 0 <= i < reads_to(t, a, x).len() ==> !((#[trigger] reads_to(t, a, x)[i]) is Opened),
    decreases x,
{
    if x > 0 {
        lemma_reads_open_nothing(t, a, x - 1);
    }
}

proof fn lemma_replies_open_nothing(q: quictls::api_spec::qs_view::SpecQuicServer, a: Seq<Act>, x: int)
    ensures
        forall|i: int| 0 <= i < replies_to(q, a, x).len() ==> !((#[trigger] replies_to(q, a, x)[i]) is Opened),
    decreases x,
{
    if x > 0 {
        lemma_replies_open_nothing(q, a, x - 1);
    }
}

/// The life `j` at view `n`, after the datagram's unit `k` at `h[at]`, which left it with `e` acts; `read`: the clock was read since.
#[verifier::opaque]
spec fn since(run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int, at: int, e: int, read: bool) -> bool {
    let l = led_of(run, units, n).0.ls[j];
    &&& j < led_of(run, units, n).0.ls.len()
    &&& e <= l.acts.len()
    &&& opens_after_clock(l, at, e)
    &&& read ==> over(l) || ticked_since(l, at, e, l.acts.len() as int)
}

#[verifier::opaque]
spec fn read_between(units: Seq<Unit>, k: int, n: int) -> bool {
    exists|q: int| k < q < n && (#[trigger] units[q] matches Unit::Observe { e } && e is Clock)
}

/// One step of a life keeps `since`: `clock`, the step read the clock.
proof fn lemma_grown(l: Life, l2: Life, at: int, e: int, read: bool, clock: bool)
    requires
        l.acts.len() <= l2.acts.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] l2.acts[i] == l.acts[i],
        0 <= e <= l.acts.len(),
        opens_after_clock(l, at, e),
        read ==> over(l) || ticked_since(l, at, e, l.acts.len() as int),
        over(l) ==> l2.acts == l.acts,
        forall|i: int| l.acts.len() <= i < l2.acts.len() && #[trigger] l2.acts[i] is Opened ==> ticked_since(l, at, e, l.acts.len() as int),
        clock && !over(l) ==> ticked_since(l2, at, e, l2.acts.len() as int),
    ensures
        opens_after_clock(l2, at, e),
        read || clock ==> over(l2) || ticked_since(l2, at, e, l2.acts.len() as int),
{
    reveal(opens_after_clock);
    assert forall|i: int, x: int| e <= i <= x && x <= l2.acts.len() && i <= l.acts.len() && ticked_since(l, at, e, i) implies ticked_since(l2, at, e, x) by {
        let t = choose|t: int| e <= t < i && ((#[trigger] l.acts[t]) matches Act::Tick { at: b } && at < b);
        assert(l2.acts[t] == l.acts[t]);
    }
    assert forall|i: int| e <= i < l2.acts.len() && #[trigger] l2.acts[i] is Opened implies ticked_since(l2, at, e, i) by {
        if i < l.acts.len() {
            assert(l.acts[i] is Opened);
            assert(ticked_since(l, at, e, i));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_opener_a_turn(units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        k < n <= units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        since(run, units, k, n, j, at, led_of(run, units, k + 1).0.ls[j].acts.len() as int, read_between(units, k, n)),
        run[k + 1].hist.len() <= run[n].hist.len(),
    decreases n,
{
    hide(server_ok_run);
    hide(led_of);
    let e = led_of(run, units, k + 1).0.ls[j].acts.len() as int;
    reveal(read_between);
    reveal(since);
    reveal(opens_after_clock);
    if n == k + 1 {
        assert(!read_between(units, k, n));
        return;
    }
    let m = n - 1;
    lemma_since(h, cfg, run, units, k, m, j, at);
    lemma_since_step(h, cfg, run, units, k, m, j, at, e);
}

/// What is read by the unit after `m` was read by `m`, or unit `m` reads the clock.
proof fn lemma_read_step(units: Seq<Unit>, k: int, m: int)
    requires
        0 <= k < m < units.len(),
    ensures
        read_between(units, k, m + 1) ==> read_between(units, k, m) || (units[m] matches Unit::Observe { e } && e is Clock),
{
    reveal(read_between);
    if read_between(units, k, m + 1) {
        let q = choose|q: int| k < q < m + 1 && (#[trigger] units[q] matches Unit::Observe { e } && e is Clock);
        if q < m {
            assert(read_between(units, k, m));
        }
    }
}

/// ... of its acts.
proof fn lemma_since_acts(run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, at: int, e: int)
    requires
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        units[k] is Datagram,
        at < run[m].hist.len(),
        world_ok(run[m], led_of(run, units, m).0),
        world_ok(run[m + 1], led_of(run, units, m + 1).0),
        0 <= j < led_of(run, units, m).0.ls.len(),
        j < led_of(run, units, m + 1).0.ls.len(),
        0 <= e <= led_of(run, units, m).0.ls[j].acts.len(),
        0 < led_of(run, units, m).0.ls[j].acts.len() <= led_of(run, units, m + 1).0.ls[j].acts.len(),
        forall|i: int|
            0 <= i < led_of(run, units, m).0.ls[j].acts.len() ==> #[trigger] led_of(run, units, m + 1).0.ls[j].acts[i] == led_of(run, units, m).0.ls[j].acts[i],
        opens_after_clock(led_of(run, units, m).0.ls[j], at, e),
        read_between(units, k, m) ==> over(led_of(run, units, m).0.ls[j]) || ticked_since(led_of(run, units, m).0.ls[j], at, e, led_of(run, units, m).0.ls[j].acts.len() as int),
    ensures
        opens_after_clock(led_of(run, units, m + 1).0.ls[j], at, e),
        read_between(units, k, m) || (units[m] matches Unit::Observe { e } && e is Clock) ==> over(led_of(run, units, m + 1).0.ls[j])
            || ticked_since(led_of(run, units, m + 1).0.ls[j], at, e, led_of(run, units, m + 1).0.ls[j].acts.len() as int),
{
    hide(led_of);
    let n = m + 1;
    let (l, l2) = (led_of(run, units, m).0.ls[j], led_of(run, units, n).0.ls[j]);
    let read = read_between(units, k, m);
    let clock = units[m] matches Unit::Observe { e } && e is Clock;
    if over(l) {
        lemma_over_stays(run[n], led_of(run, units, n).0, l, j);
    } else {
        lemma_step_new(run, units, k, m, j, at, e);
    }
    lemma_grown(l, l2, at, e, read, clock);
}

/// ... across the step of the life.
proof fn lemma_since_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, at: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        units[k] is Datagram,
        at < run[m].hist.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= e <= led_of(run, units, m).0.ls[j].acts.len(),
        opens_after_clock(led_of(run, units, m).0.ls[j], at, e),
        read_between(units, k, m) ==> over(led_of(run, units, m).0.ls[j]) || ticked_since(led_of(run, units, m).0.ls[j], at, e, led_of(run, units, m).0.ls[j].acts.len() as int),
    ensures
        run[m].hist.len() <= run[m + 1].hist.len(),
        j < led_of(run, units, m + 1).0.ls.len(),
        e <= led_of(run, units, m + 1).0.ls[j].acts.len(),
        opens_after_clock(led_of(run, units, m + 1).0.ls[j], at, e),
        read_between(units, k, m) || (units[m] matches Unit::Observe { e } && e is Clock) ==> over(led_of(run, units, m + 1).0.ls[j])
            || ticked_since(led_of(run, units, m + 1).0.ls[j], at, e, led_of(run, units, m + 1).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    lemma_step_grows(h, cfg, run, units, m, j);
    lemma_since_acts(run, units, k, m, j, at, e);
}

/// One step of the run keeps `since`.
#[verifier::spinoff_prover]
proof fn lemma_since_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, at: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        run[k + 1].hist.len() <= run[m].hist.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= e,
        since(run, units, k, m, j, at, e, read_between(units, k, m)),
    ensures
        since(run, units, k, m + 1, j, at, e, read_between(units, k, m + 1)),
        run[m].hist.len() <= run[m + 1].hist.len(),
{
    hide(server_ok_run);
    hide(led_of);
    reveal(since);
    lemma_read_step(units, k, m);
    lemma_since_next(h, cfg, run, units, k, m, j, at, e);
}

/// What one step adds to a life that is not over: a packet only after a clock read since `h[at]`, and a `Tick` if it reads the clock.
#[verifier::spinoff_prover]
proof fn lemma_step_new(run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, at: int, e: int)
    requires
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        units[k] is Datagram,
        at < run[m].hist.len(),
        world_ok(run[m], led_of(run, units, m).0),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= e <= led_of(run, units, m).0.ls[j].acts.len(),
        read_between(units, k, m) ==> ticked_since(led_of(run, units, m).0.ls[j], at, e, led_of(run, units, m).0.ls[j].acts.len() as int),
        !over(led_of(run, units, m).0.ls[j]),
    ensures
        forall|i: int|
            led_of(run, units, m).0.ls[j].acts.len() <= i < led_of(run, units, m + 1).0.ls[j].acts.len() && #[trigger] led_of(run, units, m + 1).0.ls[j].acts[i] is Opened
                ==> ticked_since(led_of(run, units, m).0.ls[j], at, e, led_of(run, units, m).0.ls[j].acts.len() as int),
        (units[m] matches Unit::Observe { e } && e is Clock) ==> ticked_since(led_of(run, units, m + 1).0.ls[j], at, e, led_of(run, units, m + 1).0.ls[j].acts.len() as int),
{
    hide(led_of);
    if opens_acts(units[m]) {
        lemma_read_since(units, k, m);
    } else {
        lemma_step_quiet(run, units, m, j);
        if units[m] matches Unit::Observe { e } && e is Clock {
            lemma_step_tick(run, units, m, j);
            let (l, l2) = (led_of(run, units, m).0.ls[j], led_of(run, units, m + 1).0.ls[j]);
            assert(l2.acts[l.acts.len() as int] == (Act::Tick { at: run[m].hist.len() as int }));
        }
    }
}

proof fn lemma_read_since(units: Seq<Unit>, k: int, m: int)
    requires
        one_opener_a_turn(units),
        0 <= k < m < units.len(),
        opens_acts(units[k]),
        opens_acts(units[m]),
    ensures
        read_between(units, k, m),
{
    reveal(read_between);
    reveal(one_opener_a_turn);
}

/// What a step of the run keeps of a life.
proof fn lemma_step_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        run[m].hist.len() <= run[m + 1].hist.len(),
        world_ok(run[m], led_of(run, units, m).0),
        world_ok(run[m + 1], led_of(run, units, m + 1).0),
        j < led_of(run, units, m + 1).0.ls.len(),
        0 < led_of(run, units, m).0.ls[j].acts.len() <= led_of(run, units, m + 1).0.ls[j].acts.len(),
        forall|i: int|
            0 <= i < led_of(run, units, m).0.ls[j].acts.len() ==> #[trigger] led_of(run, units, m + 1).0.ls[j].acts[i] == led_of(run, units, m).0.ls[j].acts[i],
{
    hide(server_ok_run);
    crate::wrote::lemma_led_step(h, cfg, run, units, m);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    assert(life_grows(w.ls[j], w2.ls[j]));
    assert(ticks_ok(run[m].hist, w.ls[j]));
    assert forall|i: int| 0 <= i < w.ls[j].acts.len() implies #[trigger] w2.ls[j].acts[i] == w.ls[j].acts[i] by {
        assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[i] == w2.ls[j].acts[i]);
    }
}

/// A life that is over does no more.
proof fn lemma_over_stays(s: SpecServer, w2: World, l: Life, j: int)
    requires
        world_ok(s, w2),
        0 <= j < w2.ls.len(),
        over(l),
        0 < l.acts.len() <= w2.ls[j].acts.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] w2.ls[j].acts[i] == l.acts[i],
    ensures
        w2.ls[j].acts == l.acts,
{
    let l2 = w2.ls[j];
    assert(ticks_ok(s.hist, l2));
    if l2.acts.len() > l.acts.len() {
        assert(l2.acts[l.acts.len() - 1] is Gone);
    }
    assert(l2.acts =~= l.acts);
}

proof fn lemma_step_quiet(run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        0 <= m < units.len(),
        !opens_acts(units[m]),
        world_ok(run[m], led_of(run, units, m).0),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        forall|i: int|
            led_of(run, units, m).0.ls[j].acts.len() <= i < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !(
            (#[trigger] led_of(run, units, m + 1).0.ls[j].acts[i]) is Opened),
{
    lemma_quiet_unit(run[m], units[m], run[m + 1], led_of(run, units, m).0, j);
    crate::timely::lemma_filled_acts(run, units, m);
}

proof fn lemma_step_tick(run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        0 <= m < units.len(),
        units[m] is Observe && units[m]->Observe_e is Clock,
        0 <= j < led_of(run, units, m).0.ls.len(),
        !over(led_of(run, units, m).0.ls[j]),
    ensures
        led_of(run, units, m + 1).0.ls[j].acts == led_of(run, units, m).0.ls[j].acts.push(Act::Tick { at: run[m].hist.len() as int }),
{
    let w = led_of(run, units, m).0;
    reveal(acts_next);
    reveal(moved_next);
    assert(moved_next(run[m], units[m], run[m + 1], w) == tick_next(run[m], w));
    assert(acts_next(run[m], units[m], run[m + 1], w) == tick_next(run[m], w));
    crate::timely::lemma_filled_acts(run, units, m);
    assert(tick_next(run[m], w).ls[j].acts =~= w.ls[j].acts.push(Act::Tick { at: run[m].hist.len() as int }));
}

/// And what the life `j` had at view `k + 1` of it stays in the run's end: the datagram's own.
#[verifier::spinoff_prover]
proof fn lemma_here_alone(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> acts_heard(h, cfg, #[trigger] ls[j]),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < ls.len(),
        opens_here_alone(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    lemma_step_grows(h, cfg, run, units, k, j);
    lemma_dgram_here(run[k], units[k], run[k + 1], led_of(run, units, k).0, j);
    crate::timely::lemma_filled_acts(run, units, k);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    let (a, z) = (led_of(run, units, k + 1).0.ls, ls);
    let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, a[j].acts.len() as int);
    reveal(opens_here_alone);
    assert forall|i: int| m <= i < e && #[trigger] z[j].acts[i] is Opened implies z[j].acts[i]->Opened_at == at && (z[j].acts[i]->Opened_p.kind is OneRtt ==> short_at(
        ev_data(h[at]), z[j].acts[i]->Opened_off)) by {
        assert(z[j].acts.take(e)[i] == z[j].acts[i]);
        assert(z[j].acts[i] == a[j].acts[i]);
        if z[j].acts[i]->Opened_p.kind is OneRtt {
            lemma_heard_short(h, cfg, z[j], i);
        }
    }
}

/// What the life `j` of the run opens after the unit of the datagram `h[at]`, it opens after a later clock read.
pub proof fn lemma_opens_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_opener_a_turn(units),
        forall|j: int| 0 <= j < ls.len() ==> acts_heard(h, cfg, #[trigger] ls[j]),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        j < ls.len(),
        opens_after_clock(ls[j], at, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
        j < led_of(run, units, k).0.ls.len() ==> opens_here_alone(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    reveal(since);
    lemma_since(h, cfg, run, units, k, units.len() as int, j, at);
    if j < led_of(run, units, k).0.ls.len() {
        lemma_here_alone(h, cfg, run, units, ls, k, j, at);
    }
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
}

/// The last clock read is one of the acts, and no read after it is.
proof fn lemma_last_tick(a: Seq<Act>, t: int)
    requires
        0 <= t < a.len(),
        a[t] is Tick,
    ensures
        ({
            &&& last_tick(a) matches Some(g)
            &&& exists|i: int| t <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: g })
        }),
    decreases a.len(),
{
    if !(a.last() is Tick) {
        lemma_last_tick(a.drop_last(), t);
        let g = last_tick(a.drop_last())->0;
        let i = choose|i: int| t <= i < a.drop_last().len() && #[trigger] a.drop_last()[i] == (Act::Tick { at: g });
        assert(a[i] == a.drop_last()[i]);
    } else {
        assert(a[a.len() - 1] == (Act::Tick { at: a.last()->Tick_at }));
    }
}

/// No clock read of the datagram's turn came after it.
#[verifier::spinoff_prover]
proof fn lemma_turn_ticks(h: Seq<Ev>, l: Life, at: int, t: int)
    requires
        ticks_ok(h, l),
        born(l) <= at,
        0 <= t < in_turn(h, l, at).len(),
        in_turn(h, l, at)[t] is Tick,
    ensures
        in_turn(h, l, at)[t]->Tick_at <= at,
{
    let x = next_clock(h, at);
    let c = in_turn(h, l, at);
    lemma_clock_next(h, at);
    lemma_clock_first(h, at);
    if until_tick(l, x) is Some {
        let k = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: x });
        assert(c[t] == l.acts[t]);
        let b = l.acts[t]->Tick_at;
        assert(b < x);
        assert(h[b] is Clock);
    } else {
        let b = l.acts[t]->Tick_at;
        assert(born(l) < b < h.len() && h[b] is Clock);
        if b > at {
            assert(x <= b);
            assert(h[x] is Clock);
            assert(!ticked(l, x));
            lemma_last_tick(l.acts, t);
            let g = last_tick(l.acts)->0;
            let i = choose|i: int| t <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: g });
            assert(g < x);
            if t < i {
                assert(b < g);
            }
        }
    }
}

/// The clock read after `h[at]` is the first one.
proof fn lemma_clock_first(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        forall|b: int| at < b < next_clock(h, at) ==> !(#[trigger] h[b] is Clock),
        next_clock(h, at) < h.len() ==> h[next_clock(h, at)] is Clock,
    decreases h.len() - at,
{
    if !(at + 1 >= h.len() || h[at + 1] is Clock) {
        lemma_clock_first(h, at + 1);
    }
}

/// No act of the datagram's turn from the `e`th on opens a packet.
pub open spec fn rest_quiet(h: Seq<Ev>, l: Life, at: int, e: int) -> bool {
    forall|i: int| e <= i < in_turn(h, l, at).len() ==> !(#[trigger] in_turn(h, l, at)[i] is Opened)
}

/// ... since what it opens later, it opens after a clock read, and the turn has none that late.
#[verifier::spinoff_prover]
pub proof fn lemma_rest_quiet(h: Seq<Ev>, l: Life, at: int, e: int)
    requires
        ticks_ok(h, l),
        born(l) <= at,
        0 <= at,
        0 <= e,
        opens_after_clock(l, at, e),
    ensures
        rest_quiet(h, l, at, e),
{
    let c = in_turn(h, l, at);
    assert forall|i: int| e <= i < c.len() implies !(#[trigger] c[i] is Opened) by {
        assert(c[i] == l.acts[i]);
        if l.acts[i] is Opened {
            reveal(opens_after_clock);
            assert(ticked_since(l, at, e, i));
            let t = choose|t: int| e <= t < i && ((#[trigger] l.acts[t]) matches Act::Tick { at: b } && at < b);
            assert(c[t] == l.acts[t]);
            lemma_turn_ticks(h, l, at, t);
        }
    }
}

} // verus!

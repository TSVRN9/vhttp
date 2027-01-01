//! Where the acts of a life stand in its whole life (`woven::whole`): `strip` forgets how many acts a packet's datagram was taken up after
//! (`Opened`'s `seen`), and `woven::moved` says it anew. `fits` keeps that, so what `heard::acts_heard` and `came::all_came` say of the
//! lives without loss recovery's acts holds of the whole ones too (docs/areas/cl-actok.md).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blind::lemma_blind_ends;
#[cfg(verus_keep_ghost)]
use crate::blind_rest::*;
use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::pathed::{last_opened, lemma_last_opened, lemma_turned_last, lemma_turned_strip, on_road, pathed, road, turned};
#[cfg(verus_keep_ghost)]
use crate::plain::{all_plain, lemma_plain_upto};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use crate::heard_step::heard_ok;
#[cfg(verus_keep_ghost)]
use crate::why_run::{all_led, lemma_led_known};
#[cfg(verus_keep_ghost)]
use crate::wrote::{leader, lemma_led_heard, lemma_led_step};
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// Act `i` of `b` is the act of `a` at its place, moved there.
pub open spec fn fit_at(a: Seq<Act>, b: Seq<Act>, i: int) -> bool {
    let n = strip(b.take(i)).len();
    n < a.len() && b[i] == moved(b.take(i), a[n as int])
}

/// `b` is `a` with loss recovery's acts put in.
#[verifier::opaque]
pub open spec fn fits(a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& plain_acts(a) && strip(a) == strip(b)
    &&& forall|i: int| 0 <= i < b.len() && !is_rec(#[trigger] b[i]) ==> fit_at(a, b, i)
}

/// Without recovery's acts, `strip` leaves out none.
pub proof fn lemma_strip_plain(a: Seq<Act>, n: int)
    requires
        plain_acts(a),
        0 <= n <= a.len(),
    ensures
        strip(a).len() == a.len(),
        strip(a.take(n)) == strip(a).take(n),
        plain_acts(a.take(n)),
    decreases a.len(),
{
    reveal(plain_acts);
    if n == a.len() {
        assert(a.take(n) =~= a);
    }
    if a.len() > 0 {
        let b = a.drop_last();
        assert(!is_rec(a[a.len() - 1]));
        assert forall|i: int| 0 <= i < b.len() implies !is_rec(#[trigger] b[i]) by {
            assert(b[i] == a[i]);
        }
        lemma_strip_plain(b, if n < a.len() { n } else { b.len() as int });
        if n < a.len() {
            assert(b.take(n) =~= a.take(n));
            assert(strip(a).take(n) =~= strip(b).take(n));
        } else {
            assert(strip(a).take(n) =~= strip(a));
        }
    } else {
        assert(strip(a).take(n) =~= strip(a));
    }
}

/// One act more, where it stands.
#[verifier::spinoff_prover]
proof fn lemma_fits_put(a: Seq<Act>, b: Seq<Act>, x: Act)
    requires
        fits(a, b),
        !is_rec(x) && !(x is Dropped),
    ensures
        fits(a.push(x), put(b, x)),
{
    reveal(fits);
    reveal(plain_acts);
    let (c, d) = (a.push(x), put(b, x));
    lemma_strip_plain(a, 0);
    assert(d == b.push(moved(b, x)));
    assert(d.drop_last() =~= b && c.drop_last() =~= a);
    assert(blank(moved(b, x)) == blank(x));
    assert(!is_rec(moved(b, x)));
    assert(strip(c) == strip(a).push(blank(x)));
    assert(strip(d) == strip(b).push(blank(x)));
    assert forall|i: int| 0 <= i < d.len() && !is_rec(#[trigger] d[i]) implies fit_at(c, d, i) by {
        assert(d.take(i) =~= b.take(i));
        if i < b.len() {
            assert(d[i] == b[i]);
            assert(fit_at(a, b, i));
        } else {
            assert(b.take(i) =~= b);
        }
    }
}

/// Recovery's acts behind.
#[verifier::spinoff_prover]
proof fn lemma_fits_join(a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>)
    requires
        fits(a, b),
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        fits(a, join(b, ys)),
{
    reveal(fits);
    let d = join(b, ys);
    lemma_strip_add(b, ys);
    assert forall|i: int| 0 <= i < d.len() && !is_rec(#[trigger] d[i]) implies fit_at(a, d, i) by {
        if i < b.len() {
            assert(d[i] == b[i]);
            assert(d.take(i) =~= b.take(i));
            assert(fit_at(a, b, i));
        } else {
            assert(d[i] == ys[i - b.len()]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fits_weave(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        fits(a, b),
        plain_acts(xs),
        0 <= n <= xs.len(),
    ensures
        fits(a + xs.take(n), weave(r, addrs, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        lemma_steps_rec(r, addrs, o, stop(r, tx, o, xs, 0));
        lemma_fits_join(a, b, run_acts(r, addrs, o, stop(r, tx, o, xs, 0)));
        assert(a + xs.take(0) =~= a);
    } else {
        let c = weave(r, addrs, tx, o, b, xs, n - 1);
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        assert(!is_rec(xs[n - 1]) && !(xs[n - 1] is Dropped)) by {
            reveal(plain_acts);
        }
        lemma_fits_weave(r, addrs, tx, o, a, b, xs, n - 1);
        lemma_fits_put(a + xs.take(n - 1), c, xs[n - 1]);
        assert((a + xs.take(n - 1)).push(xs[n - 1]) =~= a + xs.take(n));
        lemma_steps_rec(r, addrs, i, j);
        lemma_fits_join(a + xs.take(n), put(c, xs[n - 1]), run_acts(r, addrs, i, j));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fits_all(a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>)
    requires
        fits(a, b),
        plain_acts(xs),
    ensures
        fits(a + xs, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(a + xs =~= a);
    } else {
        let ys = xs.drop_last();
        assert(plain_acts(ys) && !is_rec(xs.last()) && !(xs.last() is Dropped)) by {
            reveal(plain_acts);
            assert forall|i: int| 0 <= i < ys.len() implies !is_rec(#[trigger] ys[i]) && !(ys[i] is Dropped) by {
                assert(ys[i] == xs[i]);
            }
            assert(!is_rec(xs[xs.len() - 1]));
        }
        lemma_fits_all(a, b, ys);
        lemma_fits_put(a + ys, put_all(b, ys), xs.last());
        assert((a + ys).push(xs.last()) =~= a + xs);
    }
}

/// The acts from the `i`th on opened and refused no packet.
pub open spec fn none_since(b: Seq<Act>, i: int) -> bool {
    forall|m: int| i <= m < b.len() ==> !((#[trigger] b[m]) is Opened) && !(b[m] is Refused)
}

/// Act `m` of `b`, once an act `Path` stands at `i`.
#[verifier::spinoff_prover]
proof fn lemma_fit_turned(a: Seq<Act>, b: Seq<Act>, i: int, to: Addr, m: int)
    requires
        0 <= i <= b.len(),
        0 <= m <= b.len(),
        m != i,
        none_since(b, i),
        fit_at(a, b, if m < i { m } else { m - 1 }),
    ensures
        fit_at(a, turned(b, i, to), m),
{
    hide(strip);
    hide(upto);
    let d = turned(b, i, to);
    if m < i {
        assert(d[m] == b[m] && d.take(m) =~= b.take(m));
    } else {
        assert(d[m] == b[m - 1]);
        assert(d.take(m) =~= turned(b.take(m - 1), i, to));
        lemma_turned_strip(b.take(m - 1), i, to);
        let n = strip(b.take(m - 1)).len() as int;
        assert(!(b[m - 1] is Opened) && !(b[m - 1] is Refused));
        assert(a[n] == b[m - 1]);
    }
}

/// The act that says where the connection went on (`pathed.rs`): it stands after the last packet opened, so no `seen` counts it.
#[verifier::spinoff_prover]
proof fn lemma_fits_turned(a: Seq<Act>, b: Seq<Act>, i: int, to: Addr)
    requires
        fits(a, b),
        0 <= i <= b.len(),
        none_since(b, i),
    ensures
        fits(a, turned(b, i, to)),
{
    hide(fit_at);
    hide(strip);
    reveal(fits);
    let d = turned(b, i, to);
    lemma_turned_strip(b, i, to);
    assert forall|m: int| 0 <= m < d.len() && !is_rec(#[trigger] d[m]) implies fit_at(a, d, m) by {
        if m != i {
            assert(d[m] == b[if m < i { m } else { m - 1 }]);
            lemma_fit_turned(a, b, i, to, m);
        }
    }
}

/// No act of `a` refused a packet.
#[verifier::opaque]
pub open spec fn none_bad(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Refused)
}

#[verifier::spinoff_prover]
proof fn lemma_fits_pathed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        fits(a, b),
        none_bad(a),
        0 <= n,
    ensures
        fits(a, pathed(h, b, n, from, to)),
{
    reveal(pathed);
    lemma_last_opened(b, n);
    let i = last_opened(b, n);
    if i > 0 {
        assert forall|m: int| i <= m < b.len() implies !((#[trigger] b[m]) is Opened) && !(b[m] is Refused) by {
            reveal(fits);
            reveal(none_bad);
            if b[m] is Refused {
                assert(fit_at(a, b, m));
                assert(a[strip(b.take(m)).len() as int] is Refused);
            }
        }
        lemma_fits_turned(a, b, i, to);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fits_one(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>)
    requires
        fits(a, b),
        plain_acts(xs),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> none_bad(a + xs),
    ensures
        fits(a + xs, whole_one(old, u, new, c, b, xs)),
{
    let q = new.slots[c].q.h3s.conn;
    if !(q.v_phase_spec() is Open) {
        if u matches Unit::Transmit { slot, now } && slot == c && crate::woven::ending_unit(old, new, c) {
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let (r, addrs, n) = (crate::woven::end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, xs.len() as int);
            lemma_fits_weave(r, addrs, true, o, a, b, xs, n);
            assert(xs.take(n) =~= xs);
            lemma_steps_rec(r, addrs, stop(r, true, o, xs, n), r.steps.len() as int);
            lemma_fits_join(a + xs, weave(r, addrs, true, o, b, xs, n), run_acts(r, addrs, stop(r, true, o, xs, n), r.steps.len() as int));
        } else if u is Pump && crate::woven::ending_unit(old, new, c) && crate::woven::pump_there(old, u->Pump_now, new, c) {
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let (r, addrs, n) = (crate::woven::pump_ld(old, u->Pump_now, new, c), new.slots[c].addrs, xs.len() as int);
            lemma_fits_weave(r, addrs, false, o, a, b, xs, n);
            assert(xs.take(n) =~= xs);
            lemma_steps_rec(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
            lemma_fits_join(a + xs, weave(r, addrs, false, o, b, xs, n), run_acts(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int));
        } else if u is Datagram && crate::woven::ending_unit(old, new, c) && crate::woven::cut_there(old, u->Datagram_now, new, c) {
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let (r, addrs, n) = (crate::woven::cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, xs.len() as int);
            lemma_fits_weave(r, addrs, false, o, a, b, xs, n);
            assert(xs.take(n) =~= xs);
            lemma_steps_rec(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
            lemma_fits_join(a + xs, weave(r, addrs, false, o, b, xs, n), run_acts(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int));
        } else {
            lemma_fits_all(a, b, xs);
        }
    } else {
        let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
        let (r, addrs, tx, n) = (q.ld, new.slots[c].addrs, u is Transmit, xs.len() as int);
        lemma_fits_weave(r, addrs, tx, o, a, b, xs, n);
        assert(xs.take(n) =~= xs);
        lemma_steps_rec(r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int);
        lemma_fits_join(a + xs, weave(r, addrs, tx, o, b, xs, n), run_acts(r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int));
        if on_road(old, new, c) {
            lemma_fits_pathed(new.hist, a + xs, woven(r, addrs, tx, o, b, xs), b.len() as int, road(old, c), road(new, c));
            let g = pathed(new.hist, woven(r, addrs, tx, o, b, xs), b.len() as int, road(old, c), road(new, c));
            if strays(old, u, new, c) && g.len() > 0 {
                lemma_turned_last(g, g.len() as int, road(new, c));
                lemma_fits_turned(a + xs, g, g.len() as int, road(new, c));
            }
        }
    }
}

/// The whole lives `fs` of the lives `ls`.
#[verifier::opaque]
pub open spec fn all_fit(ls: Seq<Life>, fs: Seq<Seq<Act>>) -> bool {
    ls.len() == fs.len() && forall|j: int| 0 <= j < ls.len() ==> fits(#[trigger] ls[j].acts, fs[j])
}

/// The life of an open connection refused no packet.
#[verifier::opaque]
pub open spec fn opens_heard(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> none_bad(w.ls[w.who[c]].acts)
}

proof fn lemma_opens_heard(s: SpecServer, w: World)
    requires
        heard_ok(s, w),
        all_led(s, w),
    ensures
        opens_heard(s, w),
{
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open implies none_bad(
        w.ls[w.who[c]].acts,
    ) by {
        assert forall|i: int| 0 <= i < w.ls[w.who[c]].acts.len() implies !((#[trigger] w.ls[w.who[c]].acts[i]) is Refused) by {
            crate::refused_when::lemma_open_refused(s, w, c, i);
        }
        reveal(none_bad);
    }
    reveal(opens_heard);
}

#[verifier::spinoff_prover]
proof fn lemma_fits_next(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        grows(w.ls, w2.ls),
        all_plain(w2.ls),
        all_fit(w.ls, fs),
        opens_heard(new, w2),
        0 <= j < w2.ls.len(),
    ensures
        fits(w2.ls[j].acts, whole_next(old, u, new, w, w2, fs)[j]),
{
    reveal(whole_next);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
    let xs = w2.ls[j].acts.skip(n);
    assert(w2.ls[j].acts =~= a + xs) by {
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(w2.ls[j].acts.take(n) =~= a);
        }
    }
    assert(fits(a, b)) by {
        reveal(all_fit);
        if j >= w.ls.len() {
            reveal(fits);
            reveal(plain_acts);
        } else {
            assert(fits(w.ls[j].acts, fs[j]));
        }
    }
    assert(plain_acts(xs)) by {
        reveal(all_plain);
        assert(plain_acts(w2.ls[j].acts));
        reveal(plain_acts);
        assert forall|i: int| 0 <= i < xs.len() implies !is_rec(#[trigger] xs[i]) by {
            assert(xs[i] == w2.ls[j].acts[n + i]);
        }
    }
    if led(w2, j) {
        assert(w2.who.contains_key(leader(w2, j)) && w2.who[leader(w2, j)] == j);
        reveal(opens_heard);
        lemma_fits_one(old, u, new, leader(w2, j), a, b, xs);
    } else {
        lemma_fits_all(a, b, xs);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fits_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_fit(led_of(run, units, k).0.ls, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(all_fit);
    } else {
        lemma_fits_upto(h, cfg, run, units, k - 1);
        lemma_led_step(h, cfg, run, units, k - 1);
        lemma_plain_upto(h, cfg, run, units, k);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        lemma_led_heard(h, cfg, run, units, k);
        lemma_led_known(h, cfg, run, units, k);
        lemma_opens_heard(run[k], led_of(run, units, k).0);
        let (w, w2, fs) = (led_of(run, units, k - 1).0, led_of(run, units, k).0, whole_of(run, units, k - 1));
        assert forall|j: int| 0 <= j < w2.ls.len() implies fits(#[trigger] w2.ls[j].acts, whole_of(run, units, k)[j]) by {
            lemma_fits_next(run[k - 1], units[k - 1], run[k], w, w2, fs, j);
        }
        assert(whole_of(run, units, k).len() == w2.ls.len()) by {
            reveal(wholes);
        }
        reveal(all_fit);
    }
}

/// Each whole life is its life with recovery's acts put in.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_fits(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        fits(ls[j].acts, whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    lemma_fits_upto(h, cfg, run, units, units.len() as int);
    reveal(all_fit);
    reveal(lives_are);
}

// =====================================================================================================================
// What was seen
// =====================================================================================================================

/// `upto(b, s)`: what is before it is, stripped, the first `s` acts.
#[verifier::spinoff_prover]
proof fn lemma_seen_place(b: Seq<Act>, s: nat)
    requires
        s <= strip(b).len(),
    ensures
        upto(b, s) <= b.len(),
        strip(b.take(upto(b, s) as int)) == strip(b).take(s as int),
    decreases b.len(),
{
    if b.len() == 0 || strip(b).len() <= s {
        assert(b.take(b.len() as int) =~= b);
        assert(strip(b).take(s as int) =~= strip(b));
    } else {
        let c = b.drop_last();
        lemma_seen_place(c, s);
        assert(c.take(upto(c, s) as int) =~= b.take(upto(c, s) as int));
        assert(strip(b).take(s as int) =~= strip(c).take(s as int));
    }
}

/// Act `i` of `m`, in `l`: its place, and that of what it had seen, `s` acts there and `t` here.
#[verifier::opaque]
pub open spec fn seen_as(l: Life, m: Life, n: int, i: int, s: nat, t: nat) -> bool {
    &&& alike(l, m, l.acts.take(n), m.acts.take(i))
    &&& s <= n ==> t <= i && alike(l, m, l.acts.take(s as int), m.acts.take(t as int))
}

pub open spec fn seen_of(x: Act) -> nat {
    match x {
        Act::Opened { seen, .. } | Act::Refused { seen, .. } => seen,
        _ => 0,
    }
}

proof fn lemma_starts_take(a: Seq<Act>, n: int)
    requires
        starts(a),
        0 <= n <= a.len(),
    ensures
        starts(a.take(n)),
{
    if n > 0 {
        assert(a.take(n)[0] == a[0]);
    }
}

/// Act `i` of the whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_fit_place(l: Life, m: Life, i: int) -> (n: int)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        0 <= i < m.acts.len(),
        !is_rec(m.acts[i]),
    ensures
        0 <= n < l.acts.len(),
        n == strip(m.acts.take(i)).len(),
        m.acts[i] == moved(m.acts.take(i), l.acts[n]),
        alike(l, m, l.acts.take(n), m.acts.take(i)),
        seen_as(l, m, n, i, seen_of(l.acts[n]), seen_of(m.acts[i])),
{
    reveal(seen_as);
    let (a, b) = (l.acts, m.acts);
    let n = strip(b.take(i)).len() as int;
    let s = seen_of(a[n]);
    assert(m == (Life { acts: m.acts, ..l }) && starts(a) && starts(b)) by {
        reveal(same_life);
    }
    assert(fit_at(a, b, i) && plain_acts(a) && strip(a) == strip(b)) by {
        reveal(fits);
        assert(!is_rec(b[i]));
    }
    lemma_strip_take_is(b, i);
    lemma_strip_plain(a, n);
    lemma_starts_take(a, n);
    lemma_starts_take(b, i);
    if !(a[n] is Opened || a[n] is Refused) {
        assert(s == 0 && m.acts[i] == a[n]);
        assert(b.take(0) =~= Seq::<Act>::empty() && a.take(0) =~= Seq::<Act>::empty());
    } else if s <= n {
        let t = upto(b.take(i), s);
        lemma_seen_place(b.take(i), s);
        lemma_strip_plain(a, s as int);
        lemma_starts_take(a, s as int);
        lemma_starts_take(b, t as int);
        assert(b.take(i).take(t as int) =~= b.take(t as int));
        assert(strip(b).take(n).take(s as int) =~= strip(b).take(s as int));
    }
    n
}

/// What is stripped of a beginning begins what is stripped of the whole.
proof fn lemma_strip_take_is(b: Seq<Act>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        strip(b.take(i)).len() <= strip(b).len(),
        strip(b.take(i)) == strip(b).take(strip(b.take(i)).len() as int),
    decreases b.len(),
{
    if i == b.len() {
        assert(b.take(i) =~= b);
        assert(strip(b).take(strip(b).len() as int) =~= strip(b));
    } else {
        let c = b.drop_last();
        lemma_strip_take_is(c, i);
        assert(c.take(i) =~= b.take(i));
        let k = strip(b.take(i)).len() as int;
        assert(strip(b).take(k) =~= strip(c).take(k));
    }
}

} // verus!

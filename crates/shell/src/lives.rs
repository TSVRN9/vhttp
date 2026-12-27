//! The witness of the master theorem (`master.rs`): the lives `ls` a run of the server has led, built unit by unit.
//!
//! `World` pairs each connection slot with the life it leads and each datagram of the history with the life that took it.
//! `world_ok` ties them to the server's view, and every unit has a lemma that adds its acts: a clock read ticks every life
//! that is not over (`lemma_tick`); a unit on a slot adds acts to that slot's life (`lemma_touch`), a new slot begins one
//! (`lemma_born`), a dropped one ends it (`lemma_gone`), and everything else leaves them as they are (`lemma_quiet`).
//! What the acts say of the connection's own state is the business of each clause's proof.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::route::ConnId;

verus! {

/// The lives led so far; the one each slot leads; and the life each datagram of the history belongs to.
pub struct World {
    pub ls: Seq<Life>,
    pub who: Map<ConnId, int>,
    pub owner: Map<int, int>,
}

pub open spec fn over(l: Life) -> bool {
    l.acts.last() is Gone
}

/// The parts of `life_ok` that need only the history's clock reads, and that every act takes from an event that is there.
pub open spec fn ticks_ok(h: Seq<Ev>, l: Life) -> bool {
    &&& l.acts.len() > 0
    &&& (l.acts[0] is Opened || l.acts[0] is Refused) && 0 <= born(l) < h.len()
    &&& forall|i: int| 0 <= i < l.acts.len() - 1 ==> !(#[trigger] l.acts[i] is Gone)
    &&& forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> born(l) < at < h.len() && h[at] is Clock)
    &&& forall|i: int, j: int|
        0 <= i < j < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> ((#[trigger] l.acts[j]) matches Act::Tick {
            at: b,
        } ==> at < b))
    &&& forall|at: int| born(l) < at < h.len() && #[trigger] h[at] is Clock ==> ticked(l, at) || (before_gone(l) matches Some(b) && b < at)
    &&& l.acts.last() matches Act::Gone { at } ==> gone_in(h, l.acts.drop_last(), at)
}

pub open spec fn ticked(l: Life, at: int) -> bool {
    exists|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at })
}

/// Every datagram a life takes is its own; but whose a Stateless Reset is, `client_reset` says: it names no connection, so no life
/// is given it.
pub open spec fn owns(h: Seq<Ev>, owner: Map<int, int>, l: Life, j: int) -> bool {
    forall|i: int, at: int| 0 <= i < l.acts.len() && #[trigger] takes(l.acts[i], at) ==> 0 <= at < h.len() && (l.acts[i] is Reset || owner.contains_key(at)
        && owner[at] == j)
}

/// No datagram is two connections', but for a Stateless Reset, of which `client_reset::lemma_lift_resets` has it.
pub open spec fn given_once(ls: Seq<Life>) -> bool {
    forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[k].acts[m], at)]
        0 <= j < ls.len() && 0 <= k < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len() && !(ls[j].acts[i] is Reset) && !(
        ls[k].acts[m] is Reset) && takes(ls[j].acts[i], at) && takes(ls[k].acts[m], at) ==> j == k
}

pub open spec fn world_ok(s: SpecServer, w: World) -> bool {
    &&& w.who.dom() == s.slots.dom()
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> 0 <= w.who[c] < w.ls.len() && !over(w.ls[w.who[c]])
    &&& forall|c: ConnId, d: ConnId| #[trigger] w.who.contains_key(c) && #[trigger] w.who.contains_key(d) && c != d ==> w.who[c] != w.who[d]
    &&& forall|j: int| 0 <= j < w.ls.len() ==> over(#[trigger] w.ls[j]) || led(w, j)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> ticks_ok(s.hist, #[trigger] w.ls[j])
    &&& forall|j: int| 0 <= j < w.ls.len() ==> owns(s.hist, w.owner, #[trigger] w.ls[j], j)
    &&& forall|at: int| #[trigger] w.owner.contains_key(at) ==> 0 <= at < s.hist.len() && 0 <= w.owner[at] < w.ls.len()
}

/// Some slot leads life `j`.
pub open spec fn led(w: World, j: int) -> bool {
    exists|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j
}

pub open spec fn more(l: Life, xs: Seq<Act>) -> Life {
    Life { acts: l.acts + xs, ..l }
}

/// What a unit on a slot may add: acts on datagrams it holds or that are new, and no clock read.
pub open spec fn new_acts(h: Seq<Ev>, owner: Map<int, int>, j: int, xs: Seq<Act>) -> bool {
    &&& forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Tick) && !(xs[i] is Gone)
    &&& forall|i: int, at: int| 0 <= i < xs.len() && #[trigger] takes(xs[i], at) ==> 0 <= at < h.len() && owner.contains_key(at) && owner[at] == j
}

/// The owners after a unit that gave life `j` the events of the history from `n` on.
pub open spec fn owned(owner: Map<int, int>, n: int, m: int, j: int) -> Map<int, int> {
    Map::new(owner.dom().union(vstd::set_lib::set_int_range(n, m)), |at: int| if owner.contains_key(at) { owner[at] } else { j })
}

pub proof fn lemma_sub<K, V>(a: Map<K, V>, b: Map<K, V>, k: K)
    requires
        a.submap_of(b),
        a.contains_key(k),
    ensures
        b.contains_key(k),
        a[k] == b[k],
{
    assert(a.dom().contains(k) ==> b.dom().contains(k) && a[k] == b[k]);
}

proof fn lemma_isub<K, V>(a: vstd::imap::IMap<K, V>, b: vstd::imap::IMap<K, V>, k: K)
    requires
        a.submap_of(b),
        a.contains_key(k),
    ensures
        b.contains_key(k),
        a[k] == b[k],
{
    assert(a.dom().contains(k) ==> b.dom().contains(k) && a[k] == b[k]);
}

pub proof fn lemma_grows_refl(ls: Seq<Life>)
    ensures
        grows(ls, ls),
{
}

pub proof fn lemma_grows_trans(a: Seq<Life>, b: Seq<Life>, c: Seq<Life>)
    requires
        grows(a, b),
        grows(b, c),
    ensures
        grows(a, c),
{
    assert forall|j: int| 0 <= j < a.len() implies life_grows(#[trigger] a[j], c[j]) by {
        assert(life_grows(a[j], b[j]));
        assert(life_grows(b[j], c[j]));
        assert(a[j].acts =~= c[j].acts.take(a[j].acts.len() as int)) by {
            assert forall|i: int| 0 <= i < a[j].acts.len() implies a[j].acts[i] == c[j].acts[i] by {
                assert(a[j].acts[i] == b[j].acts.take(a[j].acts.len() as int)[i]);
                assert(b[j].acts[i] == c[j].acts.take(b[j].acts.len() as int)[i]);
            }
        }
        assert forall|m: u64| #[trigger] a[j].ids.dom().contains(m) implies c[j].ids.contains_key(m) && a[j].ids[m] == c[j].ids[m] by {
            lemma_isub(a[j].ids, b[j].ids, m);
            lemma_isub(b[j].ids, c[j].ids, m);
        }
        assert forall|m: (int, int)| #[trigger] a[j].chals.dom().contains(m) implies c[j].chals.contains_key(m) && a[j].chals[m] == c[j].chals[m] by {
            lemma_isub(a[j].chals, b[j].chals, m);
            lemma_isub(b[j].chals, c[j].chals, m);
        }
        assert forall|id: u64| #[trigger] a[j].out.contains_key(id) implies c[j].out.contains_key(id) && a[j].out[id].is_prefix_of(c[j].out[id]) by {
            assert(b[j].out.contains_key(id));
            let (x, y, z) = (a[j].out[id], b[j].out[id], c[j].out[id]);
            assert(x =~= z.take(x.len() as int)) by {
                assert forall|i: int| 0 <= i < x.len() implies x[i] == z[i] by {
                    assert(x[i] == y.take(x.len() as int)[i]);
                    assert(y[i] == z.take(y.len() as int)[i]);
                }
            }
        }
    }
}

/// The server at boot has led none.
pub proof fn lemma_world_boot(s: SpecServer)
    requires
        first_view(s),
    ensures
        world_ok(s, World { ls: Seq::empty(), who: Map::empty(), owner: Map::empty() }),
{
    assert(Map::<ConnId, int>::empty().dom() =~= s.slots.dom());
}

/// The last clock read among `a` is one of `a`'s, and the largest if they are in order.
proof fn lemma_last_tick(a: Seq<Act>)
    ensures
        last_tick(a) matches Some(t) ==> exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: t }) && forall|k: int| i < k < a.len()
            ==> !(#[trigger] a[k] is Tick),
        last_tick(a) is None ==> forall|k: int| 0 <= k < a.len() ==> !(#[trigger] a[k] is Tick),
    decreases a.len(),
{
    if a.len() > 0 && !(a.last() is Tick) {
        let p = a.drop_last();
        lemma_last_tick(p);
        if let Some(t) = last_tick(a) {
            let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i] == (Act::Tick { at: t }) && forall|k: int| i < k < p.len() ==> !(
            #[trigger] p[k] is Tick);
            assert(a[i] == (Act::Tick { at: t }));
            assert forall|k: int| i < k < a.len() implies !(#[trigger] a[k] is Tick) by {
                if k < p.len() {
                    assert(p[k] == a[k]);
                }
            }
        } else {
            assert forall|k: int| 0 <= k < a.len() implies !(#[trigger] a[k] is Tick) by {
                if k < p.len() {
                    assert(p[k] == a[k]);
                }
            }
        }
    } else if a.len() > 0 {
        assert(a[a.len() - 1] is Tick);
    }
}

/// `last_tick` skips acts that are no clock read.
pub proof fn lemma_last_tick_more(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Tick),
    ensures
        last_tick(a + xs) == last_tick(a),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(a + xs =~= a);
    } else {
        assert((a + xs).drop_last() =~= a + xs.drop_last());
        assert((a + xs).last() == xs.last());
        lemma_last_tick_more(a, xs.drop_last());
    }
}

/// Where the state went stands in a longer history.
proof fn lemma_gone_in_more(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        gone_in(h, a, at),
        h.is_prefix_of(h2),
    ensures
        gone_in(h2, a, at),
{
    assert forall|b: int| last_read(a) < b < at implies !(#[trigger] h2[b] is Clock) by {
        assert(h[b] == h2[b]);
    }
}

/// Clock read `i` of `a` is no later than the last one.
proof fn lemma_tick_last(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        a[i] is Tick,
        forall|i: int, j: int| 0 <= i < j < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick {
            at: b,
        } ==> at < b)),
    ensures
        last_tick(a) matches Some(t) && a[i]->Tick_at <= t,
{
    lemma_last_tick(a);
    let t = last_tick(a)->0;
    let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t }) && forall|m: int| k < m < a.len() ==> !(#[trigger] a[m] is Tick);
    assert(i <= k);
}

/// The last clock read of a life is no earlier than any it took, and is in the history.
#[verifier::spinoff_prover]
proof fn lemma_last_read(h: Seq<Ev>, l: Life)
    requires
        ticks_ok(h, l),
    ensures
        born(l) <= last_read(l.acts) < h.len(),
        forall|b: int| #[trigger] ticked(l, b) ==> b <= last_read(l.acts),
{
    lemma_last_tick(l.acts);
    assert forall|b: int| #[trigger] ticked(l, b) implies b <= last_read(l.acts) by {
        let i = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: b });
        lemma_tick_last(l.acts, i);
    }
}

/// A life that ends now has its state gone where the history ends.
pub proof fn lemma_gone_here(h: Seq<Ev>, owner: Map<int, int>, l: Life, j: int)
    requires
        ticks_ok(h, l),
        owns(h, owner, l, j),
        !over(l),
    ensures
        gone_in(h, l.acts, h.len() as int),
{
    let a = l.acts;
    lemma_last_read(h, l);
    assert forall|b: int| last_read(a) < b < h.len() implies !(#[trigger] h[b] is Clock) by {
        if h[b] is Clock {
            assert(born(l) < b);
            assert(ticked(l, b) || (before_gone(l) matches Some(x) && x < b));
        }
    }
}

/// Where the state of a life with more acts goes.
proof fn lemma_gone_more(h: Seq<Ev>, h2: Seq<Ev>, l: Life, xs: Seq<Act>)
    requires
        l.acts.len() > 0,
        h.is_prefix_of(h2),
        l.acts.last() matches Act::Gone { at } ==> gone_in(h, l.acts.drop_last(), at),
        xs.len() > 0 ==> (xs.last() matches Act::Gone { at } ==> gone_in(h2, l.acts + xs.drop_last(), at)),
    ensures
        more(l, xs).acts.last() matches Act::Gone { at } ==> gone_in(h2, more(l, xs).acts.drop_last(), at),
{
    let m = more(l, xs);
    if xs.len() > 0 {
        assert(m.acts.drop_last() =~= l.acts + xs.drop_last());
        assert(m.acts.last() == xs.last());
    } else {
        assert(m.acts =~= l.acts);
        if l.acts.last() is Gone {
            lemma_gone_in_more(h, h2, l.acts.drop_last(), l.acts.last()->Gone_at);
        }
    }
}

/// `ticks_ok` over a longer history that read no clock, for a life with more acts that are none.
#[verifier::spinoff_prover]
pub proof fn lemma_ticks_more(h: Seq<Ev>, h2: Seq<Ev>, l: Life, xs: Seq<Act>)
    requires
        ticks_ok(h, l),
        h.is_prefix_of(h2),
        forall|at: int| h.len() <= at < h2.len() ==> !(#[trigger] h2[at] is Clock),
        xs.len() > 0 ==> !over(l),
        forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Tick),
        forall|i: int| 0 <= i < xs.len() - 1 ==> !(#[trigger] xs[i] is Gone),
        xs.len() > 0 && xs.last() is Gone ==> forall|at: int| born(l) < at < h.len() && #[trigger] h[at] is Clock ==> ticked(l, at),
        xs.len() > 0 ==> (xs.last() matches Act::Gone { at } ==> gone_in(h2, l.acts + xs.drop_last(), at)),
    ensures
        ticks_ok(h2, more(l, xs)),
        life_grows(l, more(l, xs)),
        born(more(l, xs)) == born(l),
{
    let m = more(l, xs);
    let n = l.acts.len() as int;
    assert(m.acts[0] == l.acts[0]);
    assert forall|i: int| 0 <= i < m.acts.len() implies (if i < n { m.acts[i] == l.acts[i] } else { m.acts[i] == xs[i - n] }) by {}
    lemma_last_tick_more(l.acts, xs);
    if xs.len() == 0 {
        assert(m.acts =~= l.acts);
    }
    lemma_gone_more(h, h2, l, xs);
    assert forall|at: int| born(m) < at < h2.len() && #[trigger] h2[at] is Clock implies ticked(m, at) || (before_gone(m) matches Some(b) && b < at) by {
        assert(at < h.len());
        assert(h[at] is Clock);
        if ticked(l, at) {
            let i = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at });
            assert(m.acts[i] == (Act::Tick { at }));
        }
    }
    assert forall|i: int| 0 <= i < m.acts.len() - 1 implies !(#[trigger] m.acts[i] is Gone) by {
        if i == n - 1 {
            assert(!(l.acts.last() is Gone));
        }
    }
}

/// `ticks_ok` one clock read later, for a life not over.
proof fn lemma_ticks_tick(h: Seq<Ev>, e: Ev, l: Life)
    requires
        ticks_ok(h, l),
        e is Clock,
        !over(l),
    ensures
        ticks_ok(h.push(e), more(l, seq![Act::Tick { at: h.len() as int }])),
        life_grows(l, more(l, seq![Act::Tick { at: h.len() as int }])),
{
    let at0 = h.len() as int;
    let m = more(l, seq![Act::Tick { at: at0 }]);
    let h2 = h.push(e);
    let n = l.acts.len() as int;
    assert(m.acts[0] == l.acts[0]);
    assert(m.acts[n] == (Act::Tick { at: at0 }));
    assert forall|i: int| 0 <= i < n implies m.acts[i] == l.acts[i] by {}
    assert forall|at: int| born(m) < at < h2.len() && #[trigger] h2[at] is Clock implies ticked(m, at) by {
        if at < at0 {
            assert(h[at] is Clock);
            let i = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at });
            assert(m.acts[i] == (Act::Tick { at }));
        }
    }
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Tick { at } ==> born(m) < at < h2.len()
        && h2[at] is Clock) by {
        if i < n {
            assert(l.acts[i] == m.acts[i]);
        }
    }
}

/// `ticks_ok` one clock read later, for a life that is over.
proof fn lemma_ticks_over(h: Seq<Ev>, e: Ev, l: Life)
    requires
        ticks_ok(h, l),
        over(l),
    ensures
        ticks_ok(h.push(e), l),
{
    let h2 = h.push(e);
    lemma_last_tick(l.acts);
    lemma_gone_in_more(h, h2, l.acts.drop_last(), l.acts.last()->Gone_at);
    assert(before_gone(l) matches Some(b) && b < h.len());
    assert forall|at: int| born(l) < at < h2.len() && #[trigger] h2[at] is Clock implies ticked(l, at) || (before_gone(l) matches Some(b)
        && b < at) by {
        if at < h.len() {
            assert(h[at] is Clock);
        }
    }
}

/// A clock read ticks every life that is not over.
#[verifier::spinoff_prover]
pub proof fn lemma_tick(old: SpecServer, e: Ev, new: SpecServer, w: World) -> (w2: World)
    requires
        world_ok(old, w),
        e is Clock,
        new.hist == old.hist.push(e),
        new.slots == old.slots,
    ensures
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        w2.who == w.who,
        w2.owner == w.owner,
        w2.ls.len() == w.ls.len(),
        forall|j: int| 0 <= j < w.ls.len() ==> #[trigger] w2.ls[j] == if over(w.ls[j]) {
            w.ls[j]
        } else {
            more(w.ls[j], seq![Act::Tick { at: old.hist.len() as int }])
        },
{
    let at = old.hist.len() as int;
    let xs = seq![Act::Tick { at }];
    let ls = Seq::new(w.ls.len(), |j: int| if over(w.ls[j]) { w.ls[j] } else { more(w.ls[j], xs) });
    let w2 = World { ls, ..w };
    assert forall|j: int| 0 <= j < ls.len() implies ticks_ok(new.hist, #[trigger] ls[j]) && life_grows(w.ls[j], ls[j]) && owns(
        new.hist,
        w.owner,
        ls[j],
        j,
    ) && over(ls[j]) == over(w.ls[j]) by {
        let l = w.ls[j];
        assert(ticks_ok(old.hist, l) && owns(old.hist, w.owner, l, j));
        if over(l) {
            lemma_ticks_over(old.hist, e, l);
        } else {
            lemma_ticks_tick(old.hist, e, l);
            assert(more(l, xs).acts.last() == xs[0]);
        }
        assert forall|i: int, q: int| 0 <= i < ls[j].acts.len() && #[trigger] takes(ls[j].acts[i], q) implies 0 <= q < new.hist.len()
            && (ls[j].acts[i] is Reset || w.owner.contains_key(q) && w.owner[q] == j) by {
            if i < l.acts.len() {
                assert(ls[j].acts[i] == l.acts[i]);
                assert(takes(l.acts[i], q));
            }
        }
    }
    assert forall|j: int| 0 <= j < ls.len() implies over(#[trigger] ls[j]) || led(w2, j) by {
        assert(over(w.ls[j]) || led(w, j));
        if led(w, j) {
            let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
            assert(w2.who.contains_key(c) && w2.who[c] == j);
        }
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies 0 <= w2.who[c] < ls.len() && !over(ls[w2.who[c]]) by {
        assert(w.who.contains_key(c));
        assert(over(ls[w.who[c]]) == over(w.ls[w.who[c]]));
    }
    w2
}

/// The history grew by events that are no clock read, and life `j` did `xs`; or no life did anything (`j` is None).
#[verifier::spinoff_prover]
proof fn lemma_all_more(old: SpecServer, new: SpecServer, w: World, j: Option<int>, xs: Seq<Act>, owner: Map<int, int>) -> (ls: Seq<Life>)
    requires
        world_ok(old, w),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock),
        w.owner.submap_of(owner),
        j matches Some(k) ==> 0 <= k < w.ls.len() && !over(w.ls[k]) && ticks_ok(new.hist, more(w.ls[k], xs)) && forall|i: int, at: int|
            0 <= i < xs.len() && #[trigger] takes(xs[i], at) ==> 0 <= at < new.hist.len() && owner.contains_key(at) && owner[at] == k,
    ensures
        ls == (match j {
            Some(k) => w.ls.update(k, more(w.ls[k], xs)),
            None => w.ls,
        }),
        grows(w.ls, ls),
        forall|i: int| 0 <= i < ls.len() ==> ticks_ok(new.hist, #[trigger] ls[i]) && owns(new.hist, owner, ls[i], i),
{
    let ls = match j {
        Some(k) => w.ls.update(k, more(w.ls[k], xs)),
        None => w.ls,
    };
    assert forall|i: int| 0 <= i < ls.len() implies ticks_ok(new.hist, #[trigger] ls[i]) && owns(new.hist, owner, ls[i], i) && life_grows(
        w.ls[i],
        ls[i],
    ) by {
        let l = w.ls[i];
        assert(ticks_ok(old.hist, l) && owns(old.hist, w.owner, l, i));
        if j != Some(i) {
            lemma_ticks_more(old.hist, new.hist, l, Seq::empty());
            assert(more(l, Seq::empty()).acts =~= l.acts);
        }
        assert forall|q: int, at: int| 0 <= q < ls[i].acts.len() && #[trigger] takes(ls[i].acts[q], at) implies 0 <= at < new.hist.len()
            && (ls[i].acts[q] is Reset || owner.contains_key(at) && owner[at] == i) by {
            if q < l.acts.len() {
                assert(ls[i].acts[q] == l.acts[q]);
                assert(takes(l.acts[q], at));
                if !(l.acts[q] is Reset) {
                    assert(w.owner.dom().contains(at));
                    lemma_sub(w.owner, owner, at);
                }
            } else {
                assert(j == Some(i));
                assert(ls[i].acts[q] == xs[q - l.acts.len()]);
                assert(takes(xs[q - l.acts.len()], at));
            }
        }
    }
    ls
}

/// The history grew, and no life did anything.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet(old: SpecServer, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock),
        new.slots.dom() == old.slots.dom(),
    ensures
        world_ok(new, w),
{
    let ls = lemma_all_more(old, new, w, None, Seq::empty(), w.owner);
}

/// A unit on slot `c`: its life does `xs`, on datagrams that are its own or that the unit added.
#[verifier::spinoff_prover]
pub proof fn lemma_touch(old: SpecServer, new: SpecServer, w: World, c: ConnId, xs: Seq<Act>) -> (w2: World)
    requires
        world_ok(old, w),
        old.slots.contains_key(c),
        old.hist.is_prefix_of(new.hist),
        forall|at: int| old.hist.len() <= at < new.hist.len() ==> !(#[trigger] new.hist[at] is Clock),
        new.slots.dom() == old.slots.dom(),
        new_acts(new.hist, owned(w.owner, old.hist.len() as int, new.hist.len() as int, w.who[c]), w.who[c], xs),
    ensures
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        w2.who == w.who,
        w2.owner == owned(w.owner, old.hist.len() as int, new.hist.len() as int, w.who[c]),
        w2.ls == w.ls.update(w.who[c], more(w.ls[w.who[c]], xs)),
{
    let k = w.who[c];
    assert(w.who.dom().contains(c));
    let (n, m) = (old.hist.len() as int, new.hist.len() as int);
    let owner = owned(w.owner, n, m, k);
    assert(w.owner.submap_of(owner));
    lemma_ticks_more(old.hist, new.hist, w.ls[k], xs);
    let ls = lemma_all_more(old, new, w, Some(k), xs, owner);
    let w2 = World { ls, who: w.who, owner };
    assert(!over(ls[k])) by {
        if xs.len() > 0 {
            assert(ls[k].acts.last() == xs[xs.len() - 1]);
        } else {
            assert(ls[k].acts =~= w.ls[k].acts);
        }
    }
    assert forall|j: int| 0 <= j < ls.len() implies over(#[trigger] ls[j]) || led(w2, j) by {
        assert(over(w.ls[j]) || led(w, j));
        if led(w, j) {
            let d = choose|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j;
            assert(w2.who.contains_key(d) && w2.who[d] == j);
        }
    }
    w2
}

/// Slot `c` is dropped: its life is over.
#[verifier::spinoff_prover]
pub proof fn lemma_gone(old: SpecServer, new: SpecServer, w: World, c: ConnId) -> (w2: World)
    requires
        world_ok(old, w),
        old.slots.contains_key(c),
        new.hist == old.hist,
        new.slots.dom() == old.slots.dom().remove(c),
    ensures
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        w2.who == w.who.remove(c),
        w2.owner == w.owner,
        w2.ls == w.ls.update(w.who[c], more(w.ls[w.who[c]], seq![Act::Gone { at: old.hist.len() as int }])),
{
    let k = w.who[c];
    assert(w.who.dom().contains(c));
    let xs = seq![Act::Gone { at: old.hist.len() as int }];
    lemma_gone_here(old.hist, w.owner, w.ls[k], k);
    assert(w.ls[k].acts + xs.drop_last() =~= w.ls[k].acts);
    lemma_ticks_more(old.hist, new.hist, w.ls[k], xs);
    let ls = lemma_all_more(old, new, w, Some(k), xs, w.owner);
    let w2 = World { ls, who: w.who.remove(c), owner: w.owner };
    assert(w2.who.dom() =~= new.slots.dom());
    assert(ls[k].acts.last() == xs[0]);
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies 0 <= w2.who[d] < ls.len() && !over(ls[w2.who[d]]) by {
        assert(w.who.contains_key(d) && w.who.contains_key(c));
        assert(w.who[d] != k);
    }
    assert forall|j: int| 0 <= j < ls.len() implies over(#[trigger] ls[j]) || led(w2, j) by {
        assert(over(w.ls[j]) || led(w, j));
        if j != k && led(w, j) {
            let d = choose|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j;
            assert(w2.who.contains_key(d) && w2.who[d] == j);
        }
    }
    w2
}

/// The datagram `h[n]` made slot `c`: a life `l` begins with it.
#[verifier::spinoff_prover]
pub proof fn lemma_born(old: SpecServer, new: SpecServer, w: World, c: ConnId, l: Life) -> (w2: World)
    requires
        world_ok(old, w),
        !old.slots.contains_key(c),
        new.hist.len() == old.hist.len() + 1,
        old.hist.is_prefix_of(new.hist),
        !(new.hist.last() is Clock),
        new.slots.dom() == old.slots.dom().insert(c),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        born(l) == old.hist.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Tick) && !(l.acts[i] is Gone),
        forall|i: int, at: int| 0 <= i < l.acts.len() && #[trigger] takes(l.acts[i], at) ==> at == old.hist.len(),
    ensures
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        w2.who == w.who.insert(c, w.ls.len() as int),
        w2.owner == w.owner.insert(old.hist.len() as int, w.ls.len() as int),
        w.owner.submap_of(w2.owner),
        w2.ls == w.ls.push(l),
{
    let n = old.hist.len() as int;
    let k = w.ls.len() as int;
    let owner = w.owner.insert(n, k);
    assert(!w.owner.contains_key(n));
    assert(w.owner.submap_of(owner));
    let ls0 = lemma_all_more(old, new, w, None, Seq::empty(), owner);
    let ls = w.ls.push(l);
    let w2 = World { ls, who: w.who.insert(c, k), owner };
    assert(!w.who.dom().contains(c));
    assert(w2.who.dom() =~= new.slots.dom());
    assert(!over(l)) by {
        assert(!(l.acts[l.acts.len() - 1] is Gone));
    }
    assert(ticks_ok(new.hist, l));
    assert(owns(new.hist, owner, l, k));
    assert forall|j: int| 0 <= j < ls.len() implies ticks_ok(new.hist, #[trigger] ls[j]) && owns(new.hist, owner, ls[j], j) && (over(ls[j]) || led(w2, j)) by {
        if j < k {
            assert(ls[j] == ls0[j]);
            assert(over(w.ls[j]) || led(w, j));
            if led(w, j) {
                let d = choose|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j;
                assert(w2.who.contains_key(d) && w2.who[d] == j);
            }
        } else {
            assert(w2.who.contains_key(c) && w2.who[c] == k);
        }
    }
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies 0 <= w2.who[d] < ls.len() && !over(ls[w2.who[d]]) by {
        if d != c {
            assert(w.who.contains_key(d));
            assert(ls[w.who[d]] == w.ls[w.who[d]]);
        }
    }
    assert forall|d: ConnId, e: ConnId| #[trigger] w2.who.contains_key(d) && #[trigger] w2.who.contains_key(e) && d != e implies w2.who[d]
        != w2.who[e] by {
        if d != c {
            assert(w.who.contains_key(d));
        }
        if e != c {
            assert(w.who.contains_key(e));
        }
    }
    assert forall|j: int| 0 <= j < w.ls.len() implies life_grows(#[trigger] w.ls[j], ls[j]) by {
        assert(ls[j] == w.ls[j]);
    }
    w2
}

/// What `world_ok` gives of the statement (`life_ok`, `accounts`): every clock read of a life is in it, in order, and no
/// datagram belongs to two.
pub proof fn lemma_world_accounts(s: SpecServer, w: World)
    requires
        world_ok(s, w),
    ensures
        forall|j: int, at: int| 0 <= j < w.ls.len() && born(#[trigger] w.ls[j]) < at < s.hist.len() && #[trigger] s.hist[at] is Clock ==> until_tick(
            w.ls[j],
            at,
        ) is Some || (before_gone(w.ls[j]) matches Some(b) && b < at),
        given_once(w.ls),
{
    assert forall|j: int, at: int| 0 <= j < w.ls.len() && born(#[trigger] w.ls[j]) < at < s.hist.len() && #[trigger] s.hist[at] is Clock implies until_tick(
        w.ls[j],
        at,
    ) is Some || (before_gone(w.ls[j]) matches Some(b) && b < at) by {
        assert(ticks_ok(s.hist, w.ls[j]));
        if ticked(w.ls[j], at) {
            let i = choose|i: int| 0 <= i < w.ls[j].acts.len() && #[trigger] w.ls[j].acts[i] == (Act::Tick { at });
        }
    }
    assert forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(w.ls[j].acts[i], at), takes(w.ls[k].acts[m], at)]
        0 <= j < w.ls.len() && 0 <= k < w.ls.len() && 0 <= i < w.ls[j].acts.len() && 0 <= m < w.ls[k].acts.len() && !(w.ls[j].acts[i] is Reset)
            && !(w.ls[k].acts[m] is Reset) && takes(w.ls[j].acts[i], at) && takes(w.ls[k].acts[m], at) implies j == k by {
        assert(owns(s.hist, w.owner, w.ls[j], j));
        assert(owns(s.hist, w.owner, w.ls[k], k));
    }
}

} // verus!

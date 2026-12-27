//! The path a life's connection went on at (`master::Act::Path`; carryover mm-path-act). The master theorem has the connection follow the
//! client: to where its newest 1-RTT packet with a non-probing frame came from (`current_path`; RFC 9000 §9.3). A connection that cannot
//! use that path stays where it was, or goes on at another that was validated: `pathed` puts the act that says so into the life, right
//! after the last packet that the unit opened. `went` is where the packets alone would have it, `road` where the connection is.
//! A life whose client stays at one address gets none (`lemma_pathed_home`), and the act is nothing to what else the acts say of loss
//! recovery (`lemma_turned_judged`, `lemma_turned_named`, `lemma_turned_tallied`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::acked_run::{all_named, named};
use crate::decided::*;
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::home::{home_act, homebody};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
use crate::strip::*;
#[cfg(verus_keep_ghost)]
use crate::tally::{picked, tallied};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;

verus! {

/// Where slot `c` of `s` sends: the address of its connection's path.
pub open spec fn road(s: SpecServer, c: ConnId) -> Addr {
    s.slots[c].addrs[s.slots[c].q.h3s.conn.paths.paths.active_spec()]
}

/// Slot `c` has an address for it, before the unit and after: what the act is written from.
pub open spec fn on_road(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    &&& old.slots.contains_key(c)
    &&& old.slots[c].addrs.contains_key(old.slots[c].q.h3s.conn.paths.paths.active_spec())
    &&& new.slots[c].addrs.contains_key(new.slots[c].q.h3s.conn.paths.paths.active_spec())
}

/// The last act of `a` opened a packet that the connection follows to where it came from (RFC 9000 §9.3): the newest 1-RTT packet, with a
/// frame that is no probing one.
pub open spec fn follows(a: Seq<Act>) -> bool {
    a.len() > 0 && (a.last() matches Act::Opened { p, .. } && p.kind is OneRtt && !probing(p.frames) && largest_opened(a, p.kind) == Some(p.pn))
}

/// Where the acts of `a` from the `n`th on would have a connection that was on the path to `from`.
pub open spec fn went(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr) -> Addr
    decreases a.len(),
{
    if a.len() == 0 || a.len() <= n {
        from
    } else if follows(a) {
        ev_peer(h[a.last()->Opened_at])
    } else {
        went(h, a.drop_last(), n, from)
    }
}

/// How many acts of `a` there are up to the last packet opened, if it is not among the first `n`; else 0.
pub open spec fn last_opened(a: Seq<Act>, n: int) -> int
    decreases a.len(),
{
    if a.len() == 0 || a.len() <= n {
        0
    } else if a.last() is Opened {
        a.len() as int
    } else {
        last_opened(a.drop_last(), n)
    }
}

/// `a`, the connection on the path to `to` after its first `i` acts.
pub open spec fn turned(a: Seq<Act>, i: int, y: Act) -> Seq<Act> {
    a.take(i).push(y) + a.skip(i)
}

/// Acts that say of a path what the connection made of it, and that recovery and the streams know nothing of.
pub open spec fn is_silent(y: Act) -> bool {
    y is Path || y is Lapsed
}

/// The PATH_CHALLENGE sent on path `q` of slot `c` waited for its answer before the unit, and not after it.
pub open spec fn unwaited(old: SpecServer, new: SpecServer, c: ConnId, q: PathId) -> bool {
    let (p, r) = (old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths);
    old.slots[c].addrs.contains_key(q) && p.has(q) && timed(p.path(q)) && !timed(r.path(q))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// The addresses whose challenge a timer's unit gave up: no packet comes in one, so no answer did. (Of a slot that knows two addresses:
/// one that knows its first alone asks nothing there, and has no other to go to.)
pub open spec fn lapses(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> ISet<Addr> {
    ISet::new(
        |x: Addr|
            {
                &&& u is Timer && old.slots.contains_key(c)
                &&& exists|p: PathId, q: PathId| #[trigger] old.slots[c].addrs.contains_key(p) && #[trigger] old.slots[c].addrs.contains_key(q)
                    && old.slots[c].addrs[p] != old.slots[c].addrs[q]
                &&& exists|q: PathId| #[trigger] unwaited(old, new, c, q) && old.slots[c].addrs[q] == x
            },
    )
}

/// The acts `a` of a connection that was on the path to `from` after the first `n`, and is on that to `to` now: with the act that says so,
/// if the packets opened since do not. The unit gave up the challenges to `of` before it did anything else.
#[verifier::opaque]
pub open spec fn pathed(h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr) -> Seq<Act> {
    if of != ISet::<Addr>::empty() {
        lapsed(a, n, of, from, to)
    } else {
        followed(h, a, n, from, to)
    }
}

/// The wait for the answers from `of` ended after the first `n` acts, and the connection went from `from` to `to`.
pub open spec fn lapsed(a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr) -> Seq<Act> {
    let b = turned(a, n, Act::Lapsed { of });
    if n <= 0 || n > a.len() {
        a
    } else if from != to {
        turned(b, n + 1, Act::Path { to })
    } else {
        b
    }
}

/// `pathed` of a unit that gave up no challenge.
#[verifier::opaque]
pub open spec fn followed(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr) -> Seq<Act> {
    if last_opened(a, n) > 0 && went(h, a, n, from) != to {
        turned(a, last_opened(a, n), Act::Path { to })
    } else {
        a
    }
}

// =====================================================================================================================
// What the act is nothing to
// =====================================================================================================================

/// The last act of `a` is that of `turned`, and the rest is `turned` of the rest.
pub proof fn lemma_turned_last(a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        turned(a, i, y).len() == a.len() + 1,
        i == a.len() ==> turned(a, i, y) == a.push(y),
        i < a.len() ==> turned(a, i, y) == turned(a.drop_last(), i, y).push(a.last()),
{
    if i == a.len() {
        assert(turned(a, i, y) =~= a.push(y));
    } else {
        assert(turned(a, i, y) =~= turned(a.drop_last(), i, y).push(a.last()));
    }
}

pub proof fn lemma_last_opened(a: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        last_opened(a, n) == 0 || n < last_opened(a, n) <= a.len() && a[last_opened(a, n) - 1] is Opened,
        forall|i: int| n <= i < a.len() && last_opened(a, n) <= i ==> !((#[trigger] a[i]) is Opened),
    decreases a.len(),
{
    if a.len() > n && !(a.last() is Opened) {
        lemma_last_opened(a.drop_last(), n);
        assert forall|i: int| n <= i < a.len() && last_opened(a, n) <= i implies !((#[trigger] a[i]) is Opened) by {
            if i < a.len() - 1 {
                assert(a.drop_last()[i] == a[i]);
            }
        }
    }
}

pub proof fn lemma_turned_strip(a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        strip(turned(a, i, y)) == strip(a),
    decreases a.len(),
{
    lemma_turned_last(a, i, y);
    if i == a.len() {
        assert(a.push(y).drop_last() =~= a);
    } else {
        let b = turned(a.drop_last(), i, y);
        lemma_turned_strip(a.drop_last(), i, y);
        assert(b.push(a.last()).drop_last() =~= b);
    }
}

/// Stripped of what `woven.rs` put in, the life is what it was; and what it did before stays.
pub proof fn lemma_followed_strip(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        0 <= n <= a.len(),
    ensures
        strip(followed(h, a, n, from, to)) == strip(a),
        starts(a) ==> starts(followed(h, a, n, from, to)),
        a.take(n).is_prefix_of(followed(h, a, n, from, to)),
{
    reveal(followed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        lemma_turned_strip(a, i, Act::Path { to });
        assert(turned(a, i, Act::Path { to }).take(n) =~= a.take(n));
        assert(turned(a, i, Act::Path { to })[0] == a[0]);
    }
    assert(a.take(n).take(n) =~= a.take(n));
}

/// The packets came from `x`, and there the connection stayed.
pub proof fn lemma_followed_home(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr)
    requires
        forall|i: int| 0 <= i < a.len() && n <= i && (#[trigger] a[i]) is Opened ==> ev_peer(h[a[i]->Opened_at]) == x,
    ensures
        followed(h, a, n, x, x) == a,
{
    reveal(followed);
    lemma_went_home(h, a, n, x);
}

proof fn lemma_went_home(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr)
    requires
        forall|i: int| 0 <= i < a.len() && n <= i && (#[trigger] a[i]) is Opened ==> ev_peer(h[a[i]->Opened_at]) == x,
    ensures
        went(h, a, n, x) == x,
    decreases a.len(),
{
    if a.len() > 0 && a.len() > n {
        let b = a.drop_last();
        assert(a[a.len() - 1] == a.last());
        assert forall|i: int| 0 <= i < b.len() && n <= i && (#[trigger] b[i]) is Opened implies ev_peer(h[b[i]->Opened_at]) == x by {
            assert(b[i] == a[i]);
        }
        lemma_went_home(h, b, n, x);
    }
}

/// Nothing was opened, so nothing moved it.
pub proof fn lemma_followed_still(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        0 <= n,
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        followed(h, a, n, from, to) == a,
{
    reveal(followed);
    lemma_last_opened(a, n);
}

/// What recovery decided and counted, and what left in flight.
pub proof fn lemma_turned_decided(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        flights(h, turned(a, i, y)) == flights(h, a),
        forall|k: PacketKind, pn: u64| #[trigger] decided(turned(a, i, y), k, pn) == decided(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(turned(a, i, y), k, pn) == is_counted(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(turned(a, i, y), k, pn) == is_acked(a, k, pn),
    decreases a.len(),
{
    lemma_turned_last(a, i, y);
    if i == a.len() {
        lemma_one_more(a, y);
        assert(a.push(y).drop_last() =~= a);
        assert(flights(h, a.push(y)) =~= flights(h, a));
    } else {
        let (b, c) = (a.drop_last(), turned(a.drop_last(), i, y));
        lemma_turned_decided(h, b, i, y);
        assert(b.push(a.last()) =~= a);
        lemma_one_more(b, a.last());
        lemma_one_more(c, a.last());
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_turned_judged(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
        all_judged(h, a),
    ensures
        all_judged(h, turned(a, i, y)),
    decreases a.len(),
{
    lemma_turned_last(a, i, y);
    if i == a.len() {
        lemma_judged_push(h, a, y);
    } else {
        let (b, c, x) = (a.drop_last(), turned(a.drop_last(), i, y), a.last());
        assert(all_judged(h, b) && judged(h, b, x)) by {
            reveal(all_judged);
            assert(a.take(a.len() - 1) =~= b);
            assert(judged(h, a.take(a.len() - 1), a[a.len() - 1]));
            assert forall|m: int| 0 <= m < b.len() implies judged(h, b.take(m), #[trigger] b[m]) by {
                assert(b.take(m) =~= a.take(m) && b[m] == a[m]);
            }
        }
        lemma_turned_judged(h, b, i, y);
        lemma_turned_decided(h, b, i, y);
        assert(judged(h, c, x));
        lemma_judged_push(h, c, x);
    }
}

/// The acts agree with loss recovery as they did.
pub proof fn lemma_followed_judged(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        all_judged(h, a),
        0 <= n,
    ensures
        all_judged(h, followed(g, a, n, from, to)),
        forall|r: LdRun, m: int| #[trigger] agrees(a, r, m) ==> agrees(followed(g, a, n, from, to), r, m),
{
    reveal(followed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        lemma_turned_judged(h, a, i, Act::Path { to });
        lemma_turned_decided(h, a, i, Act::Path { to });
        assert forall|r: LdRun, m: int| #[trigger] agrees(a, r, m) implies agrees(turned(a, i, Act::Path { to }), r, m) by {
            lemma_agrees_as(a, turned(a, i, Act::Path { to }), r, m);
        }
    }
}

proof fn lemma_turned_frames(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 < i <= a.len(),
    ensures
        frames_in(h, turned(a, i, y)) == frames_in(h, a),
        time_of(h, turned(a, i, y)) == time_of(h, a),
    decreases a.len(),
{
    lemma_turned_last(a, i, y);
    if i == a.len() {
        assert(a.push(y).drop_last() =~= a);
        assert(frames_in(h, a.push(y)) =~= frames_in(h, a));
    } else {
        let c = turned(a.drop_last(), i, y);
        lemma_turned_frames(h, a.drop_last(), i, y);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

/// Every packet acknowledged was named by an ACK frame that came before.
#[verifier::spinoff_prover]
proof fn lemma_turned_named(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        all_named(h, a),
        0 < i <= a.len(),
    ensures
        all_named(h, turned(a, i, y)),
{
    reveal(all_named);
    let b = turned(a, i, y);
    assert forall|m: int| 0 <= m < b.len() implies named(h, b.take(m), #[trigger] b[m]) by {
        if m < i {
            assert(b.take(m) =~= a.take(m) && b[m] == a[m]);
        } else if m > i {
            let c = a.take(m - 1);
            assert(b[m] == a[m - 1]);
            assert(b.take(m) =~= turned(c, i, y));
            lemma_turned_frames(h, c, i, y);
            assert(named(h, a.take(m - 1), a[m - 1]));
        }
    }
}

pub proof fn lemma_followed_named(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        all_named(h, a),
        0 <= n,
    ensures
        all_named(h, followed(g, a, n, from, to)),
{
    reveal(followed);
    lemma_last_opened(a, n);
    if last_opened(a, n) > 0 {
        lemma_turned_named(h, a, last_opened(a, n), Act::Path { to });
    }
}

/// As many PTOs, and as many packets acknowledged.
pub proof fn lemma_followed_tallied(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, pto: bool)
    requires
        0 <= n,
    ensures
        tallied(followed(h, a, n, from, to), pto) == tallied(a, pto),
        followed(h, a, n, from, to).len() >= a.len(),
{
    reveal(followed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        lemma_turned_tallied(a, i, Act::Path { to }, pto);
        lemma_turned_last(a, i, Act::Path { to });
    }
}

proof fn lemma_turned_tallied(a: Seq<Act>, i: int, y: Act, pto: bool)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        tallied(turned(a, i, y), pto) == tallied(a, pto),
    decreases a.len(),
{
    lemma_turned_last(a, i, y);
    if i == a.len() {
        assert(a.push(y).drop_last() =~= a);
    } else {
        let c = turned(a.drop_last(), i, y);
        lemma_turned_tallied(a.drop_last(), i, y, pto);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

// =====================================================================================================================
// ... with what a timer gave up
// =====================================================================================================================

pub proof fn lemma_lapsed_len(a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    ensures
        a.len() <= lapsed(a, n, of, from, to).len() <= a.len() + 2,
        0 <= n <= a.len() ==> lapsed(a, n, of, from, to).take(n) == a.take(n),
{
    let (y, z) = (Act::Lapsed { of }, Act::Path { to });
    if 0 < n <= a.len() {
        let b = turned(a, n, y);
        assert(b.take(n) =~= a.take(n));
        assert(turned(b, n + 1, z).take(n) =~= a.take(n));
    }
}

/// Stripped of what `woven.rs` put in, the life is what it was; and what it did before stays.
pub proof fn lemma_pathed_strip(h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    requires
        0 <= n <= a.len(),
    ensures
        strip(pathed(h, a, n, of, from, to)) == strip(a),
        starts(a) ==> starts(pathed(h, a, n, of, from, to)),
        a.take(n).is_prefix_of(pathed(h, a, n, of, from, to)),
{
    reveal(pathed);
    if of == ISet::<Addr>::empty() {
        lemma_followed_strip(h, a, n, from, to);
    } else {
        let g = lapsed(a, n, of, from, to);
        lemma_lapsed_len(a, n, of, from, to);
        assert(a.take(n).take(n) =~= a.take(n));
        if n > 0 {
            let b = turned(a, n, Act::Lapsed { of });
            lemma_turned_strip(a, n, Act::Lapsed { of });
            lemma_turned_strip(b, n + 1, Act::Path { to });
            assert(g[0] == g.take(n)[0] && a[0] == a.take(n)[0]);
        }
    }
}

/// The acts agree with loss recovery as they did.
pub proof fn lemma_pathed_judged(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    requires
        all_judged(h, a),
        0 <= n,
    ensures
        all_judged(h, pathed(g, a, n, of, from, to)),
        forall|r: LdRun, m: int| #[trigger] agrees(a, r, m) ==> agrees(pathed(g, a, n, of, from, to), r, m),
{
    reveal(pathed);
    if of == ISet::<Addr>::empty() {
        lemma_followed_judged(h, g, a, n, from, to);
    } else if 0 < n <= a.len() {
        let (y, z) = (Act::Lapsed { of }, Act::Path { to });
        let b = turned(a, n, y);
        let c = turned(b, n + 1, z);
        lemma_turned_judged(h, a, n, y);
        lemma_turned_decided(h, a, n, y);
        lemma_turned_judged(h, b, n + 1, z);
        lemma_turned_decided(h, b, n + 1, z);
        assert forall|r: LdRun, m: int| #[trigger] agrees(a, r, m) implies agrees(lapsed(a, n, of, from, to), r, m) by {
            lemma_agrees_as(a, b, r, m);
            lemma_agrees_as(b, c, r, m);
        }
    }
}

/// Every packet acknowledged was named by an ACK frame that came before.
pub proof fn lemma_pathed_named(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    requires
        all_named(h, a),
        0 <= n,
    ensures
        all_named(h, pathed(g, a, n, of, from, to)),
{
    reveal(pathed);
    if of == ISet::<Addr>::empty() {
        lemma_followed_named(h, g, a, n, from, to);
    } else if 0 < n <= a.len() {
        lemma_turned_named(h, a, n, Act::Lapsed { of });
        lemma_turned_named(h, turned(a, n, Act::Lapsed { of }), n + 1, Act::Path { to });
    }
}

/// As many PTOs, and as many packets acknowledged.
pub proof fn lemma_pathed_tallied(h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr, pto: bool)
    requires
        0 <= n,
    ensures
        tallied(pathed(h, a, n, of, from, to), pto) == tallied(a, pto),
        pathed(h, a, n, of, from, to).len() >= a.len(),
{
    reveal(pathed);
    if of == ISet::<Addr>::empty() {
        lemma_followed_tallied(h, a, n, from, to, pto);
    } else {
        lemma_lapsed_len(a, n, of, from, to);
        if 0 < n <= a.len() {
            lemma_turned_tallied(a, n, Act::Lapsed { of }, pto);
            lemma_turned_tallied(turned(a, n, Act::Lapsed { of }), n + 1, Act::Path { to }, pto);
        }
    }
}

/// The packets came from `x`, and there the connection stayed.
pub proof fn lemma_pathed_home(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr)
    requires
        forall|i: int| 0 <= i < a.len() && n <= i && (#[trigger] a[i]) is Opened ==> ev_peer(h[a[i]->Opened_at]) == x,
    ensures
        pathed(h, a, n, ISet::empty(), x, x) == a,
{
    reveal(pathed);
    lemma_followed_home(h, a, n, x);
}

/// Nothing was opened, so nothing moved it.
pub proof fn lemma_pathed_still(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        0 <= n,
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        pathed(h, a, n, ISet::empty(), from, to) == a,
{
    reveal(pathed);
    lemma_followed_still(h, a, n, from, to);
}

/// A slot whose addresses are all `x` gives up nothing.
pub proof fn lemma_lapses_home(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Addr)
    requires
        forall|q: PathId| #[trigger] old.slots[c].addrs.contains_key(q) ==> old.slots[c].addrs[q] == x,
    ensures
        lapses(old, u, new, c) == ISet::<Addr>::empty(),
{
    assert(lapses(old, u, new, c) =~= ISet::<Addr>::empty());
}

pub proof fn lemma_lapses_none(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        !(u is Timer),
    ensures
        lapses(old, u, new, c) == ISet::<Addr>::empty(),
{
    assert(lapses(old, u, new, c) =~= ISet::<Addr>::empty());
}

// =====================================================================================================================
// The addresses of a slot
// =====================================================================================================================

/// The datagram `h[at]` is life `j`'s, and came from `x`.
pub open spec fn road_came(h: Seq<Ev>, w: World, j: int, at: int, x: Addr) -> bool {
    w.owner.contains_key(at) && w.owner[at] == j && 0 <= at < h.len() && h[at] is Recv && ev_peer(h[at]) == x
}

/// From each address that a slot holds, a datagram of its life's came.
#[verifier::opaque]
pub open spec fn roads_known(s: SpecServer, w: World) -> bool {
    forall|c: ConnId, q: PathId|
        w.who.contains_key(c) && #[trigger] s.slots[c].addrs.contains_key(q) ==> exists|at: int| #[trigger] road_came(s.hist, w, w.who[c], at, s.slots[c].addrs[q])
}

/// The unit's datagram went to slot `c`.
pub open spec fn dgram_to(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c) && old.slots.contains_key(c) && delivered(
        old, c, d, from, now, rnd, new) && new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })
}

/// A unit gives a slot no address but the one that its datagram came from.
#[verifier::spinoff_prover]
proof fn lemma_addr_new(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, q: PathId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].addrs.contains_key(q),
    ensures
        old.slots[c].addrs.contains_key(q) && old.slots[c].addrs[q] == new.slots[c].addrs[q] || dgram_to(old, u, new, c) && new.slots[c].addrs[q]
            == u->Datagram_from,
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match route_spec(old.route, d) {
                SpecRoute::Existing(e) => {
                    if !(e == c && delivered(old, c, d, from, now, rnd, new)) {
                        assert(new.slots[c] == old.slots[c]);
                    }
                },
                SpecRoute::NewInitial => {
                    assert(initial_ok(old, d, from, now, rnd, new));
                    assert(new.slots[c] == old.slots[c]);
                },
                SpecRoute::Reset(e) if e == c => {},
                _ => {
                    assert(new.slots[c] == old.slots[c]);
                },
            }
        },
        Unit::Timer { now, rnd } => {},
        Unit::Pump { now, rnd } => {},
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
        },
        Unit::Slot { c: e } => {},
        Unit::Part { c: e, end, now } => {},
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_roads_on(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        world_ok(new, w2),
        w2.who == moved_next(old, u, new, w).who && w2.owner == moved_next(old, u, new, w).owner,
        w.owner.submap_of(w2.owner),
        roads_known(old, w),
    ensures
        roads_known(new, w2),
{
    reveal(roads_known);
    reveal(moved_next);
    let n = old.hist.len() as int;
    assert forall|c: ConnId, q: PathId| w2.who.contains_key(c) && #[trigger] new.slots[c].addrs.contains_key(q) implies exists|at: int| #[trigger] road_came(
        new.hist, w2, w2.who[c], at, new.slots[c].addrs[q]) by {
        assert(new.slots.dom().contains(c));
        let x = new.slots[c].addrs[q];
        if old.slots.contains_key(c) {
            assert(old.slots.dom().contains(c));
            assert(w.who.contains_key(c) && w2.who[c] == w.who[c]) by {
                lemma_who_on(old, u, new, w, c);
            }
            lemma_addr_new(old, u, new, c, q);
            if old.slots[c].addrs.contains_key(q) && old.slots[c].addrs[q] == x {
                let at = choose|at: int| #[trigger] road_came(old.hist, w, w.who[c], at, x);
                assert(w.owner.dom().contains(at));
                assert(new.hist[at] == old.hist[at]) by {
                    assert(new.hist.take(n)[at] == new.hist[at]);
                }
                assert(road_came(new.hist, w2, w2.who[c], at, x));
            } else {
                assert(!w.owner.contains_key(n));
                assert(road_came(new.hist, w2, w2.who[c], n, x));
            }
        } else {
            lemma_road_born(old, u, new, w, c, q);
            assert(road_came(new.hist, w2, w2.who[c], n, x));
        }
    }
}

proof fn lemma_who_on(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        w.who.contains_key(c),
        moved_next(old, u, new, w).who[c] == w.who[c],
{
    reveal(moved_next);
    assert(old.slots.dom().contains(c));
    if u is Datagram && new.slots != old.slots && route_spec(old.route, u->Datagram_d) is NewInitial {
        assert(accepted(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new));
        let e = new_slot(old, new);
        assert(new.slots.contains_key(e) && !old.slots.contains_key(e));
    }
}

/// A slot that the datagram made: its one address is where that came from.
#[verifier::spinoff_prover]
proof fn lemma_road_born(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId, q: PathId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        new.slots[c].addrs.contains_key(q),
    ensures
        road_came(new.hist, moved_next(old, u, new, w), moved_next(old, u, new, w).who[c], old.hist.len() as int, new.slots[c].addrs[q]),
{
    let _ = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    reveal(moved_next);
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new));
        assert(initial_ok(old, d, from, now, rnd, new));
        assert(accepted(old, d, from, now, rnd, new));
        let e = new_slot(old, new);
        assert(new.slots.contains_key(e) && !old.slots.contains_key(e));
        assert(e == c);
    }
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_roads_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        roads_known(run[k], led_of(run, units, k).0),
        k < units.len() ==> led_of(run, units, k).0.owner.submap_of(led_of(run, units, k + 1).0.owner),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_roads_upto(h, cfg, run, units, i);
        crate::wrote::lemma_led_step(h, cfg, run, units, i);
        assert(w2.who == moved_next(old, u, new, w).who && w2.owner == moved_next(old, u, new, w).owner) by {
            reveal(led_next);
            crate::h3_told::lemma_moved(old, u, new, w);
        }
        lemma_roads_on(old, u, new, w, w2);
    } else {
        reveal(roads_known);
        assert(led_of(run, units, 0).0.who =~= Map::empty());
    }
    if k < units.len() {
        crate::wrote::lemma_led_step(h, cfg, run, units, k);
        crate::amps::lemma_owner_on(run[k], units[k], run[k + 1], led_of(run, units, k).0);
        reveal(led_next);
    }
}

} // verus!

//! One order for the history and the system calls: `acts` is what the calls sent, received, read of the clock and drew, and when the stop
//! signals' descriptor was first seen ready, as one sequence in the order the calls were made; `follows` says that a history lists just that,
//! in that order.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::host::{micros, random_calls, Strs};
#[allow(unused_imports)]
use crate::sys::Call;
#[allow(unused_imports)]
use crate::theorem::Ev;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::turns::{asked, stop_seen};
#[allow(unused_imports)]
use crate::wire::{Came, Went, DRAWS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wire::{came, came_by, draw_of, drawn, went};

verus! {

/// One thing the server did or saw by a system call.
pub ghost enum Did {
    Went(Went),
    Came(Came),
    Read(u64),
    Drew(Seq<u8>),
    /// A wait after which the stop signals' descriptor was ready: the operator asked for the stop.
    Told,
}

/// What the calls `l` did, in the order they were made; `sig` is the stop signals' descriptor. A clock read right before a wait with a
/// limit is part of the wait (`wire::reads`), and a draw stands where its last call does (`wire::pools`).
#[verifier::opaque]
pub open spec fn acts(l: Seq<Call>, sig: i32) -> Seq<Did>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else if drawn(l) {
        let n = l.len() - DRAWS;
        acts(l.take(n), sig).push(Did::Drew(draw_of(Seq::new(DRAWS as nat, |i: int| l[n + i]->Random_got))))
    } else {
        let p = l.drop_last();
        match l.last() {
            Call::Clock { r } => acts(p, sig).push(Did::Read(micros(r.0, r.1) as u64)),
            Call::Wait { timeout: Some(_), .. } if p.len() > 0 && p.last() is Clock => told_by(acts(p.drop_last(), sig), l.last(), sig),
            _ => did(acts(p, sig), l.last(), sig),
        }
    }
}

/// `a`, and then what a wait `c` told.
pub open spec fn told_by(a: Seq<Did>, c: Call, sig: i32) -> Seq<Did> {
    if stop_seen(c, sig) {
        a.push(Did::Told)
    } else {
        a
    }
}

/// `a`, and then what the call `c` did, if it is no clock read and no draw.
pub open spec fn did(a: Seq<Did>, c: Call, sig: i32) -> Seq<Did> {
    match c {
        Call::Wait { .. } => told_by(a, c, sig),
        Call::Send { sa, ctl, d, r, .. } => a.push(Did::Went(Went { sa, ctl, d, ok: r == d.len() })),
        _ => match came_by(c) {
            Some(x) => a.push(Did::Came(x)),
            None => a,
        },
    }
}

/// The call an event of the history stands for, when it is recorded as soon as that call has returned.
pub open spec fn as_did(e: Ev) -> Option<Did> {
    match e {
        Ev::Clock { read, .. } => Some(Did::Read(read)),
        Ev::Rand { bytes } => Some(Did::Drew(bytes)),
        Ev::Sent { to, bytes, ok, .. } => Some(Did::Went(went(to, bytes, ok))),
        _ => None,
    }
}

/// **The history `h` lists what was done, `m`, in the order it was done**, with `w` received and not yet in it. Read both from their ends:
/// - each datagram sent, clock read and draw of the one is that of the other, so these three are one sequence, the same in both;
/// - `Ev::Recv` is when the server takes a datagram up. It was received before, and all that `h` lists after it was done after it was
///   received; between the two it was held, and no other was received (`w` is never more than one). So nothing that a datagram is the
///   reason for was done before it came. That it may have been held is why the two places differ: a turn receives, then reads its clock,
///   then takes a datagram up, or leaves it for a later turn;
/// - before `Ev::Stop` the operator asked for it (`Did::Told`);
/// - `Ev::Start` and `Ev::DfRequested` are start-up's (`host::started`), and no act here.
#[verifier::opaque]
pub open spec fn follows(m: Seq<Did>, h: Seq<Ev>, w: Seq<Came>) -> bool
    decreases m.len() + h.len(),
{
    if h.len() > 0 && (h.last() is Start || h.last() is DfRequested) {
        follows(m, h.drop_last(), w)
    } else if h.len() > 0 && h.last() is Stop {
        m.contains(Did::Told) && follows(m, h.drop_last(), w)
    } else if h.len() > 0 && h.last() is Recv && w.len() == 0 {
        follows(m, h.drop_last(), seq![came(h.last()->Recv_from, h.last()->Recv_bytes)])
    } else if m.len() == 0 {
        h.len() == 0 && w.len() == 0
    } else {
        match m.last() {
            Did::Told => follows(m.drop_last(), h, w),
            Did::Came(x) => w == seq![x] && follows(m.drop_last(), h, Seq::empty()),
            d => h.len() > 0 && as_did(h.last()) == Some(d) && follows(m.drop_last(), h.drop_last(), w),
        }
    }
}

// =====================================================================================================================
// One more call
// =====================================================================================================================

/// One more call that is no draw and no wait with a limit.
pub broadcast proof fn lemma_acts_push(l: Seq<Call>, c: Call, sig: i32)
    requires
        !(c is Random) && !(c matches Call::Wait { timeout: Some(_), .. }),
    ensures
        #[trigger] acts(l.push(c), sig) == match c {
            Call::Clock { r } => acts(l, sig).push(Did::Read(micros(r.0, r.1) as u64)),
            _ => did(acts(l, sig), c, sig),
        },
{
    reveal_with_fuel(acts, 2);
    assert(l.push(c).drop_last() =~= l);
    assert(l.push(c)[l.len() as int] == c);
}

/// A clock read and the wait it is for.
pub proof fn lemma_acts_wait(l: Seq<Call>, r: (i64, i64), c: Call, sig: i32)
    requires
        c matches Call::Wait { timeout: Some(_), .. },
    ensures
        acts(l.push(Call::Clock { r }).push(c), sig) == told_by(acts(l, sig), c, sig),
{
    let m = l.push(Call::Clock { r });
    reveal_with_fuel(acts, 2);
    assert(m.push(c).drop_last() =~= m);
    assert(m.drop_last() =~= l);
    assert(m.push(c)[m.len() as int] == c);
}

/// A draw's calls.
pub proof fn lemma_acts_drawn(l: Seq<Call>, got: Strs, sig: i32)
    requires
        got.len() == DRAWS,
    ensures
        acts(random_calls(l, got), sig) == acts(l, sig).push(Did::Drew(draw_of(got))),
{
    let m = random_calls(l, got);
    let n = m.len() - DRAWS;
    reveal_with_fuel(acts, 2);
    assert forall|i: int| n <= i < m.len() implies #[trigger] m[i] is Random by {
        assert(m[i] == Call::Random { got: got[i - n] });
    }
    assert(m.take(n) =~= l);
    assert(Seq::new(DRAWS as nat, |i: int| m[n + i]->Random_got) =~= got);
}

/// Calls that do nothing here.
pub proof fn lemma_acts_still(l: Seq<Call>, sig: i32)
    requires
        forall|i: int| 0 <= i < l.len() ==> #[trigger] crate::wire::still(l[i]),
    ensures
        acts(l, sig) == Seq::<Did>::empty(),
    decreases l.len(),
{
    reveal(acts);
    if l.len() > 0 {
        assert(crate::wire::still(l[l.len() - 1]));
        assert(!drawn(l));
        assert forall|i: int| 0 <= i < l.drop_last().len() implies #[trigger] crate::wire::still(l.drop_last()[i]) by {
            assert(l.drop_last()[i] == l[i]);
        }
        lemma_acts_still(l.drop_last(), sig);
    }
}

/// A stop that was asked for is among the acts.
pub proof fn lemma_acts_asked(l: Seq<Call>, sig: i32)
    requires
        asked(l, sig),
    ensures
        acts(l, sig).contains(Did::Told),
    decreases l.len(),
{
    reveal(acts);
    let i = choose|i: int| 0 <= i < l.len() && stop_seen(#[trigger] l[i], sig);
    let p = l.drop_last();
    if drawn(l) {
        let n = l.len() - DRAWS;
        assert(i < n) by {
            assert(l[i] is Wait);
        }
        assert(l.take(n)[i] == l[i]);
        lemma_acts_asked(l.take(n), sig);
        lemma_has_more(acts(l.take(n), sig), acts(l, sig).last());
    } else if i < l.len() - 1 {
        let limit = l.last() matches Call::Wait { timeout: Some(_), .. } && p.len() > 0 && p.last() is Clock;
        let q = if limit { p.drop_last() } else { p };
        assert(q[i] == l[i]);
        lemma_acts_asked(q, sig);
        lemma_has_more(acts(q, sig), acts(l, sig).last());
    } else {
        assert(acts(l, sig).last() == Did::Told);
        assert(acts(l, sig)[acts(l, sig).len() - 1] == Did::Told);
    }
}

proof fn lemma_has_more(a: Seq<Did>, d: Did)
    requires
        a.contains(Did::Told),
    ensures
        a.push(d).contains(Did::Told),
{
    let i = choose|i: int| 0 <= i < a.len() && a[i] == Did::Told;
    assert(a.push(d)[i] == Did::Told);
}

// =====================================================================================================================
// One more act, and one more event
// =====================================================================================================================

/// The operator asked for the stop.
pub proof fn lemma_follows_told(m: Seq<Did>, h: Seq<Ev>, w: Seq<Came>)
    requires
        follows(m, h, w),
    ensures
        follows(m.push(Did::Told), h, w),
    decreases h.len(),
{
    let n = m.push(Did::Told);
    reveal_with_fuel(follows, 2);
    assert(n.drop_last() =~= m);
    assert(n[m.len() as int] == Did::Told);
    if h.len() > 0 && (h.last() is Start || h.last() is DfRequested || h.last() is Stop) {
        lemma_follows_told(m, h.drop_last(), w);
    } else if h.len() > 0 && h.last() is Recv && w.len() == 0 {
        lemma_follows_told(m, h.drop_last(), seq![came(h.last()->Recv_from, h.last()->Recv_bytes)]);
    }
}

/// A datagram received, not yet in the history.
pub proof fn lemma_follows_came(m: Seq<Did>, h: Seq<Ev>, x: Came)
    requires
        follows(m, h, Seq::empty()),
    ensures
        follows(m.push(Did::Came(x)), h, seq![x]),
    decreases h.len(),
{
    let n = m.push(Did::Came(x));
    reveal_with_fuel(follows, 2);
    assert(n.drop_last() =~= m);
    if h.len() > 0 && (h.last() is Start || h.last() is DfRequested || h.last() is Stop) {
        if h.last() is Stop {
            lemma_has_more(m, Did::Came(x));
        }
        lemma_follows_came(m, h.drop_last(), x);
    }
}

/// An event with its call.
pub proof fn lemma_follows_both(m: Seq<Did>, h: Seq<Ev>, w: Seq<Came>, e: Ev)
    requires
        follows(m, h, w),
        as_did(e) is Some,
    ensures
        follows(m.push(as_did(e)->0), h.push(e), w),
{
    let d = as_did(e)->0;
    reveal_with_fuel(follows, 2);
    assert(m.push(d).drop_last() =~= m);
    assert(h.push(e).drop_last() =~= h);
}

/// An event that is no call of a turn's: start-up's two, and the stop once it was asked for.
pub proof fn lemma_follows_event(m: Seq<Did>, h: Seq<Ev>, w: Seq<Came>, e: Ev)
    requires
        follows(m, h, w),
        e is Start || e is DfRequested || e is Stop && m.contains(Did::Told),
    ensures
        follows(m, h.push(e), w),
{
    reveal_with_fuel(follows, 2);
    assert(h.push(e).drop_last() =~= h);
}

/// The datagram that was held is taken up.
pub proof fn lemma_follows_taken(m: Seq<Did>, h: Seq<Ev>, e: Ev)
    requires
        e is Recv,
        follows(m, h, seq![came(e->Recv_from, e->Recv_bytes)]),
    ensures
        follows(m, h.push(e), Seq::empty()),
{
    reveal_with_fuel(follows, 2);
    assert(h.push(e).drop_last() =~= h);
}

// =====================================================================================================================
// What it refuses
// =====================================================================================================================

/// An answer sent before the datagram it answers was received: the lists of what was sent and of what was received are both right, their
/// order is not.
pub proof fn lemma_answer_first_rejects(now: u64, from: crate::theorem::Addr, d: Seq<u8>, bytes: Seq<u8>, ok: bool)
    ensures
        !follows(
            seq![Did::Went(went(from, bytes, ok)), Did::Came(came(from, d))],
            seq![Ev::Recv { now, from, bytes: d }, Ev::Sent { now, to: from, bytes, ok }],
            Seq::empty(),
        ),
{
    let m = seq![Did::Went(went(from, bytes, ok)), Did::Came(came(from, d))];
    let h = seq![Ev::Recv { now, from, bytes: d }, Ev::Sent { now, to: from, bytes, ok }];
    reveal_with_fuel(follows, 2);
    assert(m.last() == Did::Came(came(from, d)));
    if follows(m, h, Seq::empty()) {
        assert(seq![came(from, d)].len() == 1);
        assert(Seq::<Came>::empty().len() == 0);
    }
}

/// A stop that nobody had asked for when the history has it, though the operator asked later.
pub proof fn lemma_stop_unasked_rejects(now: u64, read: u64, slept: Option<Option<u64>>)
    ensures
        !follows(seq![Did::Read(read), Did::Told], seq![Ev::Stop, Ev::Clock { read, now, slept }], Seq::empty()),
{
    let m = seq![Did::Read(read), Did::Told];
    let h = seq![Ev::Stop, Ev::Clock { read, now, slept }];
    reveal_with_fuel(follows, 4);
    assert(m.drop_last() =~= seq![Did::Read(read)]);
    assert(m.drop_last().drop_last() =~= Seq::<Did>::empty());
    assert(h.drop_last() =~= seq![Ev::Stop]);
}

/// The same two events with the stop asked for in time are taken: the refusals above are not of every history.
pub proof fn lemma_follows_met_rejects(now: u64, from: crate::theorem::Addr, d: Seq<u8>, bytes: Seq<u8>, ok: bool)
    ensures
        follows(
            seq![Did::Told, Did::Came(came(from, d)), Did::Went(went(from, bytes, ok))],
            seq![Ev::Recv { now, from, bytes: d }, Ev::Sent { now, to: from, bytes, ok }, Ev::Stop],
            Seq::empty(),
        ),
{
    let e = Seq::<Did>::empty();
    let x = came(from, d);
    let (r, s) = (Ev::Recv { now, from, bytes: d }, Ev::Sent { now, to: from, bytes, ok });
    let h = Seq::<Ev>::empty();
    assert(follows(e, h, Seq::empty())) by {
        reveal(follows);
    }
    lemma_follows_told(e, h, Seq::empty());
    lemma_follows_came(e.push(Did::Told), h, x);
    let m = e.push(Did::Told).push(Did::Came(x));
    lemma_follows_taken(m, h, r);
    lemma_follows_both(m, h.push(r), Seq::empty(), s);
    let m2 = m.push(Did::Went(went(from, bytes, ok)));
    assert(m2[0] == Did::Told);
    lemma_follows_event(m2, h.push(r).push(s), Seq::empty(), Ev::Stop);
    assert(m2 =~= seq![Did::Told, Did::Came(x), Did::Went(went(from, bytes, ok))]);
    assert(h.push(r).push(s).push(Ev::Stop) =~= seq![r, s, Ev::Stop]);
}

} // verus!

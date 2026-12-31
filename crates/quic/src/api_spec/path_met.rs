//! What became of a PATH_CHALLENGE sent in 1200 bytes, at any later point of its path's history (RFC 9000 §8.2, §14.2; row
//! mm-rec-paths). It was answered, by its own data or a later one's; or it is still out; or the path carries 1200 bytes; or it is
//! marked as one that carries none; or, the path not validated, every kept challenge that an answer could still validate it
//! with unmarked was sent after it (`lost`). So no answer brings a path back as usable past a probe it lost.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::path_run::{lemma_may_before, run_may, val_may, val_run, val_step, PathVal};
#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::lifecycle::{spec_sat3, spec_sat_add};
#[cfg(verus_keep_ghost)]
use crate::path::{lost_push, lost_trim, past_has, past_older, past_push, past_trim, MAX_PAST, PAST_CAP};

verus! {

/// The history `t` sent a challenge with the data `x` at `s` or later.
pub open spec fn asked_from(t: Seq<AmpEv>, s: int, x: [u8; 8]) -> bool {
    exists|i: int| s <= i < t.len() && (#[trigger] t[i] matches AmpEv::Asked { data, .. } && data == x)
}

/// After `s` it took an answer with the data of a challenge sent at `s` or later, and before the answer.
pub open spec fn answered_from(t: Seq<AmpEv>, s: int) -> bool {
    exists|e: int| s < e < t.len() && (#[trigger] t[e] matches AmpEv::Answered(x) && asked_from(t.take(e), s, x))
}

/// No validation was started over a challenge that had gone and was still timed: the server gives such a one up first
/// (`Expired`), as it serves its due timers before what starts one.
pub open spec fn none_replaced(t: Seq<AmpEv>) -> bool {
    forall|e: int| 0 <= e < t.len() && (#[trigger] t[e]) is Started ==> val_run(t.take(e)).owed || val_run(t.take(e)).challenge is None
}

/// Each validation started from `t` to `t2` was started with no challenge timed: none, or one that had not gone.
pub open spec fn started_free(t: Seq<AmpEv>, t2: Seq<AmpEv>) -> bool {
    forall|e: int| t.len() <= e < t2.len() && (#[trigger] t2[e]) is Started ==> val_run(t2.take(e)).owed || val_run(t2.take(e)).challenge is None
}

/// The challenge sent at `s` is the one out, and the last that went.
pub open spec fn out_still(t: Seq<AmpEv>, s: int) -> bool {
    let v = val_run(t);
    &&& !v.owed
    &&& v.challenge == Some((t[s]->Asked_data, spec_sat_add(t[s]->Asked_now, spec_sat3(t[s]->Asked_pto_us)), t[s]->Asked_padded))
    &&& forall|i: int| s < i < t.len() ==> !((#[trigger] t[i]) is Asked)
}

/// Each kept challenge whose answer would not leave the path marked was sent at `s` or later.
pub open spec fn covered(t: Seq<AmpEv>, s: int) -> bool {
    let v = val_run(t);
    forall|x: [u8; 8]| #[trigger] past_has(v.past, x) && !past_older(v.past, x, v.lost) ==> asked_from(t, s, x)
}

/// What became of the challenge sent at `s`.
pub open spec fn disposed(t: Seq<AmpEv>, s: int) -> bool {
    let v = val_run(t);
    ||| answered_from(t, s)
    ||| v.mtu_ok
    ||| out_still(t, s)
    ||| v.mtu_failed
    ||| !(v.state is Validated) && covered(t, s)
}

/// The challenge out was sent at `s` or later.
pub open spec fn out_later(t: Seq<AmpEv>, s: int) -> bool {
    let v = val_run(t);
    !v.owed && v.challenge is Some ==> asked_from(t, s, (v.challenge->0).0)
}

proof fn lemma_has_push(s: Seq<([u8; 8], bool)>, e: ([u8; 8], bool), x: [u8; 8])
    requires
        past_has(s.push(e), x),
    ensures
        x == e.0 || past_has(s, x),
{
    let b = choose|b: bool| #[trigger] s.push(e).contains((x, b));
    let i = choose|i: int| 0 <= i < s.push(e).len() && s.push(e)[i] == (x, b);
    if i < s.len() {
        assert(s[i] == (x, b));
        assert(s.contains((x, b)));
    }
}

proof fn lemma_has_at(s: Seq<([u8; 8], bool)>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        past_has(s, s[i].0),
{
    assert(s.contains(s[i]));
    assert(s[i] == (s[i].0, s[i].1));
}

/// Not older than the lost ones: an entry at `lost` or later has the data, or none before it has.
proof fn lemma_not_older(s: Seq<([u8; 8], bool)>, x: [u8; 8], lost: u8)
    requires
        past_has(s, x),
        lost <= s.len(),
        !past_older(s, x, lost),
    ensures
        past_has(s.skip(lost as int), x),
{
    let b = choose|b: bool| #[trigger] s.contains((x, b));
    let i = choose|i: int| 0 <= i < s.len() && s[i] == (x, b);
    if i >= lost {
        assert(s.skip(lost as int)[i - lost] == (x, b));
        lemma_has_at(s.skip(lost as int), i - lost);
    } else {
        assert(s.take(lost as int)[i] == (x, b));
        lemma_has_at(s.take(lost as int), i);
    }
}

/// `lost` never counts more than is kept.
proof fn lemma_lost_bound(t: Seq<AmpEv>)
    ensures
        val_run(t).lost <= val_run(t).past.len() <= PAST_CAP,
    decreases t.len(),
{
    reveal_with_fuel(val_run, 1);
    if t.len() > 0 {
        lemma_lost_bound(t.drop_last());
    }
}

/// Pushing an entry onto the kept ones, with `lost` counted down where the oldest goes: what is not older after has the new
/// data, or was not older before.
proof fn lemma_push_older(s: Seq<([u8; 8], bool)>, e: ([u8; 8], bool), lost: u8, x: [u8; 8])
    requires
        lost <= s.len() <= PAST_CAP,
        past_has(past_push(s, e), x),
        !past_older(past_push(s, e), x, lost_push(s, lost)),
    ensures
        x == e.0 || past_has(s, x) && !past_older(s, x, lost),
{
    let p = past_push(s, e);
    let l = lost_push(s, lost);
    lemma_not_older(p, x, l);
    let q = p.skip(l as int);
    let b = choose|b: bool| #[trigger] q.contains((x, b));
    let i = choose|i: int| 0 <= i < q.len() && q[i] == (x, b);
    let drop = if s.len() < PAST_CAP { 0int } else { 1int };
    let j = i + l + drop;
    if j < s.len() {
        assert(s[j] == (x, b));
        lemma_has_at(s, j);
        if j >= lost {
            assert(s.skip(lost as int)[j - lost] == (x, b));
            lemma_has_at(s.skip(lost as int), j - lost);
        } else {
            // the oldest went and none was lost: nothing is older than none
            assert(lost == 0);
        }
    } else {
        assert(q[i] == e);
    }
}

/// ... and trimming them.
proof fn lemma_trim_older(s: Seq<([u8; 8], bool)>, lost: u8, x: [u8; 8])
    requires
        lost <= s.len(),
        past_has(past_trim(s), x),
        !past_older(past_trim(s), x, lost_trim(s, lost)),
    ensures
        past_has(s, x) && !past_older(s, x, lost),
{
    let p = past_trim(s);
    let l = lost_trim(s, lost);
    lemma_not_older(p, x, l);
    let q = p.skip(l as int);
    let b = choose|b: bool| #[trigger] q.contains((x, b));
    let i = choose|i: int| 0 <= i < q.len() && q[i] == (x, b);
    let drop = if s.len() > MAX_PAST { 1int } else { 0int };
    let j = i + l + drop;
    assert(s[j] == (x, b));
    lemma_has_at(s, j);
    if j >= lost {
        assert(s.skip(lost as int)[j - lost] == (x, b));
        lemma_has_at(s.skip(lost as int), j - lost);
    } else {
        assert(lost == 0);
    }
}

/// What the history without its last event has of the sends and answers, the whole has.
proof fn lemma_grown_from(t: Seq<AmpEv>, s: int)
    requires
        0 <= s < t.len() - 1,
    ensures
        forall|x: [u8; 8]| #[trigger] asked_from(t.drop_last(), s, x) ==> asked_from(t, s, x),
        answered_from(t.drop_last(), s) ==> answered_from(t, s),
        t.take(t.len() - 1) =~= t.drop_last(),
{
    let d = t.drop_last();
    assert forall|x: [u8; 8]| #[trigger] asked_from(d, s, x) implies asked_from(t, s, x) by {
        let i = choose|i: int| s <= i < d.len() && (#[trigger] d[i] matches AmpEv::Asked { data, .. } && data == x);
        assert(t[i] == d[i]);
    }
    if answered_from(d, s) {
        let e = choose|e: int| s < e < d.len() && (#[trigger] d[e] matches AmpEv::Answered(x) && asked_from(d.take(e), s, x));
        assert(t[e] == d[e] && d.take(e) =~= t.take(e));
        assert(answered_from(t, s));
    }
}

/// What holds of a history that replaced no timed challenge holds of its front.
proof fn lemma_none_front(t: Seq<AmpEv>)
    requires
        t.len() > 0,
        none_replaced(t),
    ensures
        none_replaced(t.drop_last()),
        t.last() is Started ==> val_run(t.drop_last()).owed || val_run(t.drop_last()).challenge is None,
{
    let d = t.drop_last();
    assert forall|e: int| 0 <= e < d.len() && (#[trigger] d[e]) is Started implies val_run(d.take(e)).owed || val_run(d.take(e)).challenge is None by {
        assert(d[e] == t[e] && d.take(e) =~= t.take(e));
    }
    let n = t.len() - 1;
    assert(t.take(n) =~= d);
    assert(t[n] == t.last());
}

/// Every challenge sent in 1200 bytes is disposed of, in any history that the rules allow and that replaced no timed one.
pub proof fn lemma_disposed(t: Seq<AmpEv>, s: int)
    requires
        run_may(t),
        none_replaced(t),
        0 <= s < t.len(),
        t[s] is Asked,
        t[s]->Asked_padded,
    ensures
        disposed(t, s),
        out_later(t, s),
    decreases t.len(),
{
    let d = t.drop_last();
    assert(run_may(d) && val_may(val_run(d), t.last())) by {
        reveal_with_fuel(run_may, 1);
    }
    if s == t.len() - 1 {
        lemma_at_send(t, s);
    } else {
        assert(d[s] == t[s]);
        lemma_none_front(t);
        lemma_disposed(d, s);
        lemma_lost_bound(d);
        lemma_disposed_step(t, s);
    }
}

/// The send itself.
proof fn lemma_at_send(t: Seq<AmpEv>, s: int)
    requires
        t.len() > 0,
        s == t.len() - 1,
        t[s] is Asked,
    ensures
        disposed(t, s),
        out_later(t, s),
{
    assert(t[s] == t.last());
    assert(val_run(t) == val_step(val_run(t.drop_last()), t.last()));
    assert(asked_from(t, s, t[s]->Asked_data));
    assert(out_still(t, s));
}

/// One event on.
proof fn lemma_disposed_step(t: Seq<AmpEv>, s: int)
    requires
        0 <= s < t.len() - 1,
        t[s] is Asked,
        t[s]->Asked_padded,
        val_may(val_run(t.drop_last()), t.last()),
        t.last() is Started ==> val_run(t.drop_last()).owed || val_run(t.drop_last()).challenge is None,
        val_run(t.drop_last()).lost <= val_run(t.drop_last()).past.len() <= PAST_CAP,
        disposed(t.drop_last(), s),
        out_later(t.drop_last(), s),
    ensures
        disposed(t, s),
        out_later(t, s),
{
    let d = t.drop_last();
    lemma_grown_from(t, s);
    lemma_out_later(t, s);
    if !answered_from(t, s) && !val_run(t).mtu_ok {
        assert(!val_run(d).mtu_ok) by {
            lemma_ok_stays(t);
        }
        if out_still(d, s) {
            lemma_from_out(t, s);
        } else if val_run(d).mtu_failed {
            lemma_from_marked(t, s);
        } else {
            lemma_from_covered(t, s);
        }
    }
}

/// A path that carries 1200 bytes goes on to.
proof fn lemma_ok_stays(t: Seq<AmpEv>)
    requires
        t.len() > 0,
    ensures
        val_run(t.drop_last()).mtu_ok ==> val_run(t).mtu_ok,
{
    assert(val_run(t) == val_step(val_run(t.drop_last()), t.last()));
}

/// `out_later` keeps.
proof fn lemma_out_later(t: Seq<AmpEv>, s: int)
    requires
        0 <= s < t.len() - 1,
        val_may(val_run(t.drop_last()), t.last()),
        out_later(t.drop_last(), s),
    ensures
        out_later(t, s),
{
    let d = t.drop_last();
    let v = val_run(d);
    let w = val_run(t);
    assert(w == val_step(v, t.last()));
    if !w.owed && w.challenge is Some {
        let x = (w.challenge->0).0;
        match t.last() {
            AmpEv::Asked { data, .. } => {
                assert(t[t.len() - 1] == t.last());
                assert(asked_from(t, s, x));
            },
            _ => {
                assert(!v.owed && v.challenge == w.challenge);
                let i = choose|i: int| s <= i < d.len() && (#[trigger] d[i] matches AmpEv::Asked { data, .. } && data == x);
                assert(t[i] == d[i]);
            },
        }
    }
}

/// The step from the challenge out.
proof fn lemma_from_out(t: Seq<AmpEv>, s: int)
    requires
        0 <= s < t.len() - 1,
        t[s] is Asked,
        t[s]->Asked_padded,
        val_may(val_run(t.drop_last()), t.last()),
        t.last() is Started ==> val_run(t.drop_last()).owed || val_run(t.drop_last()).challenge is None,
        val_run(t.drop_last()).lost <= val_run(t.drop_last()).past.len() <= PAST_CAP,
        out_still(t.drop_last(), s),
        !val_run(t).mtu_ok,
    ensures
        disposed(t, s),
{
    let d = t.drop_last();
    let v = val_run(d);
    let w = val_run(t);
    assert(w == val_step(v, t.last()));
    assert(d[s] == t[s]);
    let x = t[s]->Asked_data;
    assert(t.take(d.len() as int) =~= d);
    assert(asked_from(d, s, x));
    assert forall|i: int| s < i < d.len() implies !((#[trigger] t[i]) is Asked) by {
        assert(d[i] == t[i]);
    }
    match t.last() {
        AmpEv::Answered(y) => {
            assert(t[t.len() - 1] == t.last());
            if y == x {
                assert(answered_from(t, s));
            } else {
                assert(out_still(t, s));
            }
        },
        AmpEv::Expired { .. } => {
            assert(t[t.len() - 1] == t.last());
            if !(v.state is Validated) {
                let p = past_push(v.past, (x, true));
                assert(w.past == p);
                assert(w.lost == (p.len() - 1) as u8);
                assert forall|y: [u8; 8]| #[trigger] past_has(w.past, y) && !past_older(w.past, y, w.lost) implies asked_from(t, s, y) by {
                    lemma_not_older(p, y, w.lost);
                    let q = p.skip(w.lost as int);
                    assert(q =~= seq![(x, true)]);
                    let b = choose|b: bool| #[trigger] q.contains((y, b));
                    assert(y == x);
                    assert(t[s] == t[s]);
                }
            }
        },
        AmpEv::Asked { .. } => {
        },
        AmpEv::Started { .. } => {
        },
        AmpEv::Validated => {
        },
        _ => {
            assert(out_still(t, s)) by {
                assert forall|i: int| s < i < t.len() implies !((#[trigger] t[i]) is Asked) by {
                    if i < d.len() {
                        assert(d[i] == t[i]);
                    }
                }
            }
        },
    }
}

/// The step from a marked path.
proof fn lemma_from_marked(t: Seq<AmpEv>, s: int)
    requires
        0 <= s < t.len() - 1,
        val_may(val_run(t.drop_last()), t.last()),
        out_later(t.drop_last(), s),
        val_run(t.drop_last()).mtu_failed,
        !val_run(t).mtu_ok,
    ensures
        disposed(t, s),
{
    let d = t.drop_last();
    let v = val_run(d);
    let w = val_run(t);
    assert(w == val_step(v, t.last()));
    assert(t.take(d.len() as int) =~= d);
    match t.last() {
        AmpEv::Answered(y) => {
            assert(t[t.len() - 1] == t.last());
            if !w.mtu_failed {
                assert(!v.owed && v.challenge is Some && (v.challenge->0).0 == y);
                assert(answered_from(t, s));
            }
        },
        _ => {},
    }
}

/// The step from a path not validated that covers it.
proof fn lemma_from_covered(t: Seq<AmpEv>, s: int)
    requires
        0 <= s < t.len() - 1,
        val_may(val_run(t.drop_last()), t.last()),
        t.last() is Started ==> val_run(t.drop_last()).owed || val_run(t.drop_last()).challenge is None,
        val_run(t.drop_last()).lost <= val_run(t.drop_last()).past.len() <= PAST_CAP,
        out_later(t.drop_last(), s),
        !(val_run(t.drop_last()).state is Validated),
        covered(t.drop_last(), s),
        !val_run(t).mtu_ok,
    ensures
        disposed(t, s),
{
    let d = t.drop_last();
    let v = val_run(d);
    let w = val_run(t);
    assert(w == val_step(v, t.last()));
    assert(t.take(d.len() as int) =~= d);
    assert forall|x: [u8; 8]| asked_from(d, s, x) implies asked_from(t, s, x) by {
        let i = choose|i: int| s <= i < d.len() && (#[trigger] d[i] matches AmpEv::Asked { data, .. } && data == x);
        assert(t[i] == d[i]);
    }
    match t.last() {
        AmpEv::Answered(y) => {
            assert(t[t.len() - 1] == t.last());
            if !v.owed && v.challenge is Some && (v.challenge->0).0 == y {
                assert(answered_from(t, s));
            } else if !past_older(v.past, y, v.lost) {
                assert(asked_from(d, s, y));
                assert(answered_from(t, s));
            } else {
                assert(w.mtu_failed || w.mtu_ok);
            }
        },
        AmpEv::Expired { .. } => {
            let c = v.challenge->0;
            assert(asked_from(t, s, c.0));
            let p = past_push(v.past, (c.0, c.2));
            assert(w.past == p);
            assert forall|y: [u8; 8]| #[trigger] past_has(w.past, y) && !past_older(w.past, y, w.lost) implies asked_from(t, s, y) by {
                if c.2 {
                    assert(w.lost == (p.len() - 1) as u8);
                    lemma_not_older(p, y, w.lost);
                    let q = p.skip(w.lost as int);
                    assert(q =~= seq![(c.0, c.2)]);
                    let b = choose|b: bool| #[trigger] q.contains((y, b));
                    assert(y == c.0);
                } else {
                    lemma_push_older(v.past, (c.0, c.2), v.lost, y);
                    if y != c.0 {
                        assert(asked_from(d, s, y));
                    }
                }
            }
        },
        AmpEv::Asked { .. } => {
            assert forall|y: [u8; 8]| #[trigger] past_has(w.past, y) && !past_older(w.past, y, w.lost) implies asked_from(t, s, y) by {
                lemma_trim_older(v.past, v.lost, y);
                assert(asked_from(d, s, y));
            }
        },
        AmpEv::Validated => {},
        _ => {
            assert(w.past == v.past && w.lost == v.lost);
            assert forall|y: [u8; 8]| #[trigger] past_has(w.past, y) && !past_older(w.past, y, w.lost) implies asked_from(t, s, y) by {
                assert(asked_from(d, s, y));
            }
        },
    }
}

} // verus!

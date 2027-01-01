//! A datagram sent starts no path validation (RFC 9000 §8.2.1: a PATH_CHALLENGE goes out for a validation already begun): what a
//! poll's events (`path_heard::paths_sent`) do to the challenge of a path's history (`path_run::val_run`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_on::of_send;
#[cfg(verus_keep_ghost)]
use super::path_heard::{asked_pto, frame_out, path_frames, paths_sent, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use super::path_run::{lemma_may_before, path_ran, run_may, val_may, val_run};
#[cfg(verus_keep_ghost)]
use crate::lifecycle::{spec_sat3, spec_sat_add};
#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::{expiry, timed, Paths};

verus! {

/// Event `e` sent no challenge.
pub open spec fn unasking(e: AmpEv) -> bool {
    of_send(e) && !(e is Asked)
}

/// Events of a send leave the validation the one it was: the same data waits, or none did and none does; and the state stays.
/// Where none of them sent a challenge, the challenge stays as it was, waited or owed.
pub proof fn lemma_sends_keep(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        tr_grew(a, b),
        forall|m: int| a.len() <= m < b.len() ==> of_send(#[trigger] b[m]),
        run_may(b),
    ensures
        val_run(b).state == val_run(a).state,
        val_run(b).challenge is Some <==> val_run(a).challenge is Some,
        val_run(b).challenge is Some ==> (val_run(b).challenge->0).0 == (val_run(a).challenge->0).0,
        (forall|m: int| a.len() <= m < b.len() ==> !(#[trigger] b[m] is Asked)) ==> val_run(b).challenge == val_run(a).challenge && val_run(
            b).owed == val_run(a).owed,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(tr_grew(a, c)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
                assert(b[i] == a[i]);
            }
        }
        assert forall|m: int| a.len() <= m < c.len() implies of_send(#[trigger] c[m]) by {
            assert(c[m] == b[m]);
        }
        lemma_sends_keep(a, c);
        assert(of_send(b[b.len() - 1]));
        assert(b.last() == b[b.len() - 1]);
        if forall|m: int| a.len() <= m < b.len() ==> !(#[trigger] b[m] is Asked) {
            assert forall|m: int| a.len() <= m < c.len() implies !(#[trigger] c[m] is Asked) by {
                assert(c[m] == b[m]);
            }
        }
    }
}

/// What a poll added to a path's history: events of a send.
proof fn lemma_poll_events(a: Paths, b: Paths, d: SpecOutDatagram, now: u64, q: PathId)
    requires
        paths_sent(a, b, Some(d), now),
    ensures
        tr_grew(tr(a, q), tr(b, q)),
        forall|m: int| tr(a, q).len() <= m < tr(b, q).len() ==> of_send(#[trigger] tr(b, q)[m]),
        q != d.path ==> tr(b, q) == tr(a, q),
{
    reveal(paths_sent);
    if q == d.path {
        let (t, u, fs) = (tr(a, d.path), tr(b, d.path), path_frames(d));
        assert forall|m: int| t.len() <= m < u.len() implies of_send(#[trigger] u[m]) by {
            if m < u.len() - 1 {
                let i = m - t.len();
                assert(frame_out(u[t.len() + i], fs[i], now, crate::datagram::out_datagram_len(d)));
            } else {
                assert(u[m] == u.last());
            }
        }
    }
}

/// A held path's history is allowed.
proof fn lemma_held_ran(p: Paths, q: PathId)
    requires
        p.wf(),
        p.has(q),
    ensures
        run_may(tr(p, q)),
        val_run(tr(p, q)).state == p.path(q).state,
        val_run(tr(p, q)).challenge == p.path(q).challenge,
        val_run(tr(p, q)).owed == p.path(q).owed,
{
    p.lemma_wf();
    assert(p.ever(q));
    let y = p.path(q);
    assert(crate::path::path_ok(y));
    assert(tr(p, q) == y.amp_trace);
    assert(path_ran(y));
    p.lemma_val(q);
    reveal(path_ran);
}

/// A poll that sent `r` starts no validation on a path held before and after: the challenge there has the data it had, and there is
/// one exactly if there was.
pub proof fn lemma_sent_no_validation(a: Paths, b: Paths, r: Option<SpecOutDatagram>, now: u64, q: PathId)
    requires
        paths_sent(a, b, r, now),
        a.wf(),
        b.wf(),
        a.has(q),
        b.has(q),
    ensures
        b.path(q).state == a.path(q).state,
        b.path(q).challenge is Some <==> a.path(q).challenge is Some,
        b.path(q).challenge is Some ==> (b.path(q).challenge->0).0 == (a.path(q).challenge->0).0,
        !(r matches Some(d) && d.path == q) ==> b.path(q).challenge == a.path(q).challenge && b.path(q).owed == a.path(q).owed,
{
    lemma_held_ran(a, q);
    lemma_held_ran(b, q);
    let (t, u) = (tr(a, q), tr(b, q));
    match r {
        None => {
            reveal(paths_sent);
            reveal(super::path_heard::tr_same);
            assert(u == t);
        },
        Some(d) => {
            lemma_poll_events(a, b, d, now, q);
            lemma_sends_keep(t, u);
        },
    }
}

/// A path that a poll left waiting for an answer waited before it, the same, unless the datagram went on it and has a
/// PATH_CHALLENGE with the data the path waits for.
pub proof fn lemma_sent_timed(a: Paths, b: Paths, r: Option<SpecOutDatagram>, now: u64, q: PathId)
    requires
        paths_sent(a, b, r, now),
        a.wf(),
        b.wf(),
        a.has(q),
        b.has(q),
        timed(b.path(q)),
    ensures
        timed(a.path(q)) && b.path(q).challenge == a.path(q).challenge || (r matches Some(d) && d.path == q && exists|i: int|
            0 <= i < path_frames(d).len() && #[trigger] path_frames(d)[i] == SpecFrame::PathChallenge((b.path(q).challenge->0).0@)),
{
    lemma_sent_no_validation(a, b, r, now, q);
    lemma_held_ran(a, q);
    lemma_held_ran(b, q);
    match r {
        None => {},
        Some(d) => if d.path == q {
            let (t, u, fs) = (tr(a, q), tr(b, q), path_frames(d));
            lemma_poll_events(a, b, d, now, q);
            if forall|m: int| t.len() <= m < u.len() ==> !(#[trigger] u[m] is Asked) {
                lemma_sends_keep(t, u);
                assert(expiry(b.path(q)) == expiry(a.path(q)));
            } else {
                let m = choose|m: int| t.len() <= m < u.len() && (#[trigger] u[m]) is Asked;
                reveal(paths_sent);
                assert(u.last() is Sent);
                assert(m < u.len() - 1);
                let i = m - t.len();
                let n = crate::datagram::out_datagram_len(d);
                assert(frame_out(u[t.len() + i], fs[i], now, n));
                let x = fs[i]->PathChallenge_0;
                assert(fs[i] == SpecFrame::PathChallenge(x));
                assert(u[m]->Asked_data@ == x);
                assert(run_may(u));
                lemma_asked_data(t, u, m);
                assert(x == (b.path(q).challenge->0).0@);
            }
        },
    }
}

/// Once a challenge went, nothing a send does times it again.
proof fn lemma_no_ask(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        tr_grew(a, b),
        forall|i: int| a.len() <= i < b.len() ==> of_send(#[trigger] b[i]),
        run_may(b),
        val_run(a).challenge is Some,
        !val_run(a).owed,
    ensures
        val_run(b).challenge == val_run(a).challenge,
        !val_run(b).owed,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(tr_grew(a, c)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
                assert(b[i] == a[i]);
            }
        }
        assert forall|i: int| a.len() <= i < c.len() implies of_send(#[trigger] c[i]) by {
            assert(c[i] == b[i]);
        }
        lemma_may_before(c, b);
        lemma_no_ask(a, c);
        assert(of_send(b[b.len() - 1]));
        assert(b.take(c.len() as int) =~= c);
        assert(val_may(val_run(b.take(c.len() as int)), b[c.len() as int]));
    }
}

/// A datagram that carries a PATH_CHALLENGE leaves its path timing that data, three times its PTO from the send (RFC 9000
/// §8.2.4).
pub proof fn lemma_sent_asked(a: Paths, b: Paths, d: SpecOutDatagram, now: u64, pto: u64, i: int)
    requires
        paths_sent(a, b, Some(d), now),
        asked_pto(a, b, d.path, pto),
        b.wf(),
        b.has(d.path),
        0 <= i < path_frames(d).len(),
        path_frames(d)[i] is PathChallenge,
    ensures
        b.path(d.path).challenge is Some,
        (b.path(d.path).challenge->0).0@ == path_frames(d)[i]->PathChallenge_0,
        (b.path(d.path).challenge->0).1 == spec_sat_add(now, spec_sat3(pto)),
        !b.path(d.path).owed,
{
    let q = d.path;
    let (t, u, fs) = (tr(a, q), tr(b, q), path_frames(d));
    lemma_held_ran(b, q);
    lemma_poll_events(a, b, d, now, q);
    let m = t.len() + i;
    let x = fs[i]->PathChallenge_0;
    assert(fs[i] == SpecFrame::PathChallenge(x));
    reveal(paths_sent);
    assert(frame_out(u[t.len() + i], fs[i], now, crate::datagram::out_datagram_len(d)));
    assert(u[m] is Asked && u[m]->Asked_data@ == x);
    assert(u[m]->Asked_pto_us == pto) by {
        reveal(asked_pto);
    }
    let v = u.take(m + 1);
    assert(run_may(v)) by {
        lemma_may_before(v, u);
    }
    assert(v.drop_last() =~= u.take(m));
    assert(v.last() == u[m]);
    assert(val_run(v).challenge is Some && !val_run(v).owed);
    assert(tr_grew(v, u)) by {
        assert forall|k: int| 0 <= k < v.len() implies #[trigger] u[k] == v[k] by {}
    }
    assert forall|k: int| v.len() <= k < u.len() implies of_send(#[trigger] u[k]) by {
        assert(t.len() <= k < u.len());
    }
    lemma_no_ask(v, u);
}

/// A challenge sent among the events of a send has the data that waits after them.
proof fn lemma_asked_data(a: Seq<AmpEv>, b: Seq<AmpEv>, m: int)
    requires
        tr_grew(a, b),
        forall|i: int| a.len() <= i < b.len() ==> of_send(#[trigger] b[i]),
        run_may(b),
        a.len() <= m < b.len(),
        b[m] is Asked,
    ensures
        val_run(b).challenge is Some,
        (val_run(b).challenge->0).0@ == b[m]->Asked_data@,
    decreases b.len(),
{
    let c = b.drop_last();
    assert(tr_grew(a, c)) by {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(b[i] == a[i]);
        }
    }
    assert forall|i: int| a.len() <= i < c.len() implies of_send(#[trigger] c[i]) by {
        assert(c[i] == b[i]);
    }
    assert(of_send(b[b.len() - 1]));
    assert(b.last() == b[b.len() - 1]);
    if m < b.len() - 1 {
        assert(c[m] == b[m]);
        lemma_asked_data(a, c, m);
        let e = b.last();
        lemma_sends_keep(c, b);
    }
}

} // verus!

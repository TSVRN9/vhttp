//! `master::gone_ok`, the clause, of a connection to one address that the packet itself ended, or that we closed for a reason it brought and we
//! need not close for (`brought_close`), after it (RFC 9000 §10.2). The clause counts the least period that the packet's cuts give
//! (`ended_for`), and the server kept the state that long from the packet on (`lasted_for`), whatever an ACK frame of it did to the probe
//! timeout. `gone_still` asks that the ACK did nothing; this does not.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::gone_first::took_whole;
use crate::gone_closed::{lemma_before, lemma_by_waited, lemma_end_time};
use crate::gone_idle::{clocked, lemma_time_on};
use crate::gone_still::close_timely;
use crate::home::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]

verus! {

/// Act `s` of `a` is the last packet the connection took, and `e` acts are the first that end it: that packet's own, or our close for the reason
/// it brought. A close of ours is in the acts and nothing held it back, no token came and nobody asked.
pub open spec fn closed_brought(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int, e: int| #[trigger] brought_at(h, cfg, l, a, at, s, e)
}

pub open spec fn brought_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int, e: int) -> bool {
    &&& crate::gone_first::took_far(h, a, s)
    &&& s < e <= a.len() && ending(h, cfg, l, a.take(e))
    &&& forall|i: int| 0 <= i < e ==> !ending(h, cfg, l, #[trigger] a.take(i))
    &&& e == s + 1 || brought_close(h, cfg, l, a.take(e), s)
    &&& closed_by_us(h, a) is Some && close_timely(h, a, s + 1) && !asked_ever(h, a)
}

/// `gone_ok` of such a life, whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_brought(h: Seq<Ev>, cfg: SpecConfig, m: Life, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        took_whole(h, cfg, m),
        closed_brought(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    if spent(h, cfg, m, a) {
        // its numbers are used up: the clause's own ground
        return;
    }
    let (s, e) = choose|s: int, e: int| #[trigger] brought_at(h, cfg, m, a, at, s, e);
    lemma_took_it(h, cfg, m, s);
    lemma_brought_cases(h, cfg, m, s, e, x);
}

/// `took_whole` of that packet.
proof fn lemma_took_it(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        !spent(h, cfg, m, m.acts.drop_last()),
        m.acts.len() > 0 && m.acts.last() is Gone,
        took_whole(h, cfg, m),
        crate::gone_first::took_far(h, m.acts.drop_last(), s),
        !asked_ever(h, m.acts.drop_last()),
    ensures
        ({
            let a = m.acts.drop_last();
            lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
{
    let a = m.acts.drop_last();
    assert(crate::gone_first::took_far(h, a, s));
}

/// The wait had run out, or the three PTOs: from the packet on, or from a later end.
#[verifier::spinoff_prover]
proof fn lemma_brought_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, e: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        brought_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s, e),
        ({
            let a = m.acts.drop_last();
            lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    assert(crate::gone_first::took_far(h, a, s));
    assert(live_act(a[s]));
    lemma_before(h, m, x);
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    assert forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) implies s < n by {
        if n <= s {
            assert(works_on(a, n));
        }
    }
    assert forall|i: int| 0 <= i <= s implies !ending(h, cfg, m, #[trigger] a.take(i + 0)) by {
        assert(!ending(h, cfg, m, a.take(i)));
        assert(a.take(i + 0) =~= a.take(i));
    }
    if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_by_waited(h, cfg, m, s, n, x);
    } else if lasted_for(h, cfg, m, a, s + 1) {
        lemma_from_packet(h, cfg, m, s, e, x);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        crate::gone_still::lemma_after_lasted(h, cfg, m, s, n, x);
    }
}

/// The connection ended no later than the packet's time.
#[verifier::spinoff_prover]
proof fn lemma_ended_by(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, e: int)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 1,
        0 < s < e <= m.acts.len() - 1,
        closed_by_us(h, m.acts.drop_last()) is Some,
        ending(h, cfg, m, m.acts.drop_last().take(e)),
        forall|i: int| 0 <= i < e ==> !ending(h, cfg, m, #[trigger] m.acts.drop_last().take(i)),
        forall|i: int| s + 1 <= i < m.acts.len() - 1 && (#[trigger] m.acts.drop_last()[i]) is Sent && closed_by_us(h, m.acts.drop_last().take(i)) is None
            ==> time_of(h, m.acts.drop_last().take(i)) == time_of(h, m.acts.drop_last().take(s + 1)),
    ensures
        time_of(h, m.acts.drop_last().take(e)) <= time_of(h, m.acts.drop_last().take(s + 1)),
{
    hide(ending);
    let a = m.acts.drop_last();
    lemma_times(h, m);
    assert(!ending(h, cfg, m, a.take(0))) by {
        assert(0 < e);
    }
    let f = lemma_end_time(h, cfg, m, a, s + 1);
    assert(f == e) by {
        if f < e {
            assert(!ending(h, cfg, m, a.take(f)));
        } else if e < f {
            assert(!ending(h, cfg, m, a.take(e)));
        }
    }
}

/// The clock does not go back along the acts.
#[verifier::spinoff_prover]
proof fn lemma_times(h: Seq<Ev>, m: Life)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 1,
    ensures
        forall|i: int, j: int|
            0 < i <= j <= m.acts.len() - 1 ==> time_of(h, #[trigger] m.acts.drop_last().take(i)) <= time_of(h, #[trigger] m.acts.drop_last().take(j)),
{
    let a = m.acts.drop_last();
    assert forall|i: int, j: int| 0 < i <= j <= a.len() implies time_of(h, #[trigger] a.take(i)) <= time_of(h, #[trigger] a.take(j)) by {
        assert(a.take(i) =~= m.acts.take(i) && a.take(j) =~= m.acts.take(j));
        lemma_time_on(h, m, i, j);
    }
}

/// The period the connection is kept for from its end is no longer than the one the packet's cuts give.
#[verifier::spinoff_prover]
proof fn lemma_period_least(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int, e: int)
    requires
        crate::gone_first::took_far(h, a, s),
        s < e <= a.len(),
        e == s + 1 || brought_close(h, cfg, m, a.take(e), s),
    ensures
        ended_for(h, cfg, m, a.take(e), false) <= ended_for(h, cfg, m, a.take(s + 1), false),
{
    let (b, c) = (a.take(s + 1), a.take(e));
    assert(0 < s < a.len() && a[s] is Opened);
    assert(b.last() == a[s]);
    if e > s + 1 {
        assert(c.take(s + 1) =~= b);
        assert(c[s] == a[s]);
        assert(!(c.last() is Opened)) by {
            assert(c.last() == a[e - 1]);
            assert(!heard_act(a[e - 1]));
        }
        crate::closing_period::lemma_brought_least(h, cfg, m, c, s);
    } else {
        assert(c =~= b);
    }
}

/// The connection ended no later than the packet's time, and the period it is kept for is no longer than that packet's cuts give.
#[verifier::spinoff_prover]
proof fn lemma_from_packet(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, e: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 1,
        brought_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s, e),
        lasted_for(h, cfg, m, m.acts.drop_last(), s + 1),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    assert(0 < s < a.len()) by {
        assert(crate::gone_first::took_far(h, a, s));
    }
    // `close_timely` holds for a client that never proved its address, and `lasted_for` says it of one that did
    lemma_ended_by(h, cfg, m, s, e);
    lemma_period_least(h, cfg, m, a, s, e);
    assert(time_of(h, a.take(s + 1)) + ended_for(h, cfg, m, a.take(s + 1), false) <= time_of(h, a));
    let t = lemma_ends_at(h, cfg, m, a, s + 1, e);
    lemma_gone_by_end(h, cfg, m, a, t);
}

/// The clause's first ground.
#[verifier::spinoff_prover]
proof fn lemma_gone_by_end(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, t: int)
    requires
        end_at(h, cfg, m, a, false) == Some(t),
        t <= time_of(h, a),
    ensures
        gone_ok(h, cfg, m, a),
{
}

/// The wait from its end, which came by the time of act `n` and is no longer than what `lasted_for` counts from there.
#[verifier::spinoff_prover]
proof fn lemma_ends_at(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, n: int, e: int) -> (t: int)
    requires
        0 < e <= a.len(),
        ending(h, cfg, m, a.take(e)),
        forall|i: int| 0 <= i < e ==> !ending(h, cfg, m, #[trigger] a.take(i)),
        time_of(h, a.take(e)) <= time_of(h, a.take(n)),
        ended_for(h, cfg, m, a.take(e), false) <= ended_for(h, cfg, m, a.take(n), false),
        time_of(h, a.take(n)) + ended_for(h, cfg, m, a.take(n), false) <= time_of(h, a),
    ensures
        end_at(h, cfg, m, a, false) == Some(t),
        t <= time_of(h, a),
{
    crate::gone_probed::lemma_first_end(h, cfg, m, a, e);
    time_of(h, a.take(e)) + ended_for(h, cfg, m, a.take(e), false)
}

} // verus!

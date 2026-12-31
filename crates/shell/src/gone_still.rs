//! `master::gone_ok`, the clause, of a connection to one address that we closed after a packet that did not end it (RFC 9000 §10.2): HTTP/3 or
//! a rule that we need not close for found the reason in what that packet brought, or a timer did. `gone_first::took_whole` names a period. Where
//! no cut of the packet's frames gave a shorter one than the whole packet (`ended_for` is `kept_for`: a packet with no ACK, or whose ACK did
//! not raise the probe timeout), or the close is an application's, which HTTP/3 makes only once all the frames are taken, the period from the
//! packet is `lasted_at`'s. Where the unit that ended the connection came after the packet's, the period it names is `lasted_at`'s or
//! `waited_at`'s itself, however the probe timeout moved. Each runs from a time no later than the close.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::gone_first::{closed_whole, lasted_whole, took_whole};
use crate::gone_closed::{lemma_before, lemma_by_waited, lemma_end_time, lemma_ended_by, lemma_same_kept};
use crate::gone_idle::{clocked, lemma_time_on};
use crate::home::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]

verus! {

/// We closed after a packet: the last thing the connection did while open was to take it (`gone_first::took_far`), nothing had ended the
/// connection before, the period from the packet is the whole packet's (`whole_period`) or a whole one had passed since a later time
/// (`waited_at`, `lasted_at`), a close of ours is in the acts, the client had proved its address or the first close went at the packet's
/// time (`close_timely`), and no other ground of a drop is there.
pub open spec fn closed_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] after_close_at(h, cfg, l, a, at, s)
}

/// The period that `gone_took` names for the packet `a[s]` is the whole packet's: no cut of its frames gave a shorter one, or the close was
/// found only once all were taken.
pub open spec fn whole_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    ended_for(h, cfg, l, a.take(s + 1), false) == kept_for(h, cfg, l, a.take(s + 1), false) || closed_whole(h, a)
}

/// ... act `s` of `a` is that packet.
pub open spec fn after_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& crate::gone_first::took_far(a, s)
    &&& whole_period(h, cfg, l, a, s) || (exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n))
    &&& closed_by_us(h, a) is Some && close_timely(h, a, s + 1) && !(token_came(h, a, at) && !was_reset(a)) && !asked_ever(h, a)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

/// Nothing held the first close back, or could not have: the client had proved its address, or every datagram we sent after the first `n` acts and
/// before a close had gone went at their time.
pub open spec fn close_timely(h: Seq<Ev>, a: Seq<Act>, n: int) -> bool {
    !unproved(a) || forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Sent && closed_by_us(h, a.take(i)) is None ==> time_of(h, a.take(i))
        == time_of(h, a.take(n))
}

/// `gone_ok` of such a life, whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_after(h: Seq<Ev>, cfg: SpecConfig, m: Life, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        took_whole(h, cfg, m),
        closed_after(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        // its numbers are used up: the clause's own ground
        return;
    }
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] after_close_at(h, cfg, m, a, at, s);
    lemma_took_it(h, cfg, m, s);
    lemma_after_cases(h, cfg, m, s, x);
}

/// `took_whole` of that packet.
proof fn lemma_took_it(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        !spent(h, cfg, m, m.acts.drop_last()),
        m.acts.len() > 0 && m.acts.last() is Gone,
        took_whole(h, cfg, m),
        after_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
    ensures
        ({
            let a = m.acts.drop_last();
            took_so(h, cfg, m, a, s) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
{
    let a = m.acts.drop_last();
    assert(crate::gone_first::took_far(a, s));
}

/// It was kept from the packet on: for the whole packet's period, if it is an application's close or the AEAD limit's.
pub open spec fn took_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    lasted_for(h, cfg, l, a, s + 1) && (closed_whole(h, a) ==> lasted_whole(h, cfg, l, a, s + 1))
}

/// After the packet's act nothing is heard and TLS is not called; and whatever nothing works on comes after it.
proof fn lemma_quiet_after(h: Seq<Ev>, m: Life, s: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        crate::gone_first::took_far(m.acts.drop_last(), s),
    ensures
        homebody(h, m.acts.drop_last(), x),
        forall|v: int| s + 1 <= v < m.acts.drop_last().len() ==> !live_act(#[trigger] m.acts.drop_last()[v]) && !(m.acts.drop_last()[v] is Tls),
        forall|n: int| 0 <= n <= m.acts.drop_last().len() && !#[trigger] works_on(m.acts.drop_last(), n) ==> s < n,
{
    let a = m.acts.drop_last();
    assert(crate::gone_first::took_far(a, s));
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
}

/// The wait had run out, or the three PTOs: from the packet on, or from a later end.
#[verifier::spinoff_prover]
proof fn lemma_after_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        after_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
        ({
            let a = m.acts.drop_last();
            took_so(h, cfg, m, a, s) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    assert(crate::gone_first::took_far(a, s));
    lemma_quiet_after(h, m, s, x);
    if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_by_waited(h, cfg, m, s, n, x);
    } else if took_so(h, cfg, m, a, s) && whole_period(h, cfg, m, a, s) {
        assert(!works_on(a, s + 1));
        lemma_took_case(h, cfg, m, s);
        lemma_after_lasted(h, cfg, m, s, s + 1, x);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_after_lasted(h, cfg, m, s, n, x);
    }
}

/// ... the latter: the first is from the packet on.
proof fn lemma_took_case(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        0 <= s < m.acts.drop_last().len(),
        !works_on(m.acts.drop_last(), s + 1),
        took_so(h, cfg, m, m.acts.drop_last(), s),
        whole_period(h, cfg, m, m.acts.drop_last(), s),
    ensures
        lasted_at(h, cfg, m, m.acts.drop_last(), s + 1),
{
}

/// The connection ended no later than the time `lasted_at` counts from, and its probe timeout did not move in between.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_after_lasted(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 1,
        ({
            let a = m.acts.drop_last();
            &&& 0 <= s < n <= a.len()
            &&& closed_by_us(h, a) is Some && close_timely(h, a, s + 1)
            &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, m, #[trigger] a.take(i + 0))
            &&& lasted_at(h, cfg, m, a, n)
            &&& forall|v: int| s + 1 <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls)
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    lemma_before(h, m, x);
    assert forall|i: int, j: int| 0 < i <= j <= a.len() implies time_of(h, #[trigger] a.take(i)) <= time_of(h, #[trigger] a.take(j)) by {
        assert(a.take(i) =~= m.acts.take(i) && a.take(j) =~= m.acts.take(j));
        lemma_time_on(h, m, i, j);
    }
    assert(!ending(h, cfg, m, a.take(0))) by {
        let z: int = 0;
        assert(!ending(h, cfg, m, a.take(z + 0)));
    }
    // for a client that never proved its address the close went at the packet's time, which is no later than `n`'s
    let k = if unproved(a) { s + 1 } else { n };
    let e = lemma_end_time(h, cfg, m, a, k);
    assert(time_of(h, a.take(k)) <= time_of(h, a.take(n)));
    assert(e > s) by {
        if e <= s {
            assert(!ending(h, cfg, m, a.take(e + 0)));
        }
    }
    assert(kept_for(h, cfg, m, a.take(e), false) == kept_for(h, cfg, m, a.take(n), false)) by {
        lemma_same_kept(h, cfg, m, a, s + 1, e, x);
        lemma_same_kept(h, cfg, m, a, s + 1, n, x);
    }
    lemma_ended_by(h, cfg, m, a, e, n);
}

} // verus!

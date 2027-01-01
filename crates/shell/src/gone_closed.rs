//! `master::gone_ok`, the clause, of a connection to one address that ended: it is kept for three PTOs (RFC 9000 §10.2), which is the closing
//! period that `end_at` names (`gone_kept`, `gone_took`). By a packet it took (`closed_by_packet`): the client's CONNECTION_CLOSE, or a violation
//! seen in that packet; it came first of its datagram, and nothing had ended the connection before it. By what we sent after
//! (`closed_by_server`): a close of ours went out to a client that had proved its address, and nothing had ended the connection before our last
//! datagram.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone_idle::{clocked, lemma_gone_late, lemma_still, lemma_time_on};
use crate::gone_waited::lemma_three;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::gone_first::took_far;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]

verus! {

/// The last thing the connection did while open was to take a packet after which it was over, the first packet of its datagram (`took_far`),
/// nothing having ended it before; and no other ground of a drop is there.
pub open spec fn closed_by_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] packet_close_at(h, cfg, l, a, at, s)
}

/// ... act `s` of `a` is that packet.
pub open spec fn packet_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& took_far(a, s) && ending(h, cfg, l, a.take(s + 1))
    &&& !asked_ever(h, a)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

/// We closed: a close of ours went out, the client had proved its address, and nothing had ended the connection before the last datagram it sent
/// while open (`spoke_last`); and no other ground of a drop is there.
pub open spec fn closed_by_server(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] server_close_at(h, cfg, l, a, at, s)
}

/// ... act `s` of `a` is that datagram.
pub open spec fn server_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& spoke_last(a, s)
    &&& closed_by_us(h, a) is Some && !unproved(a) && !asked_ever(h, a)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

/// `end_at` tells of the first acts after which the connection was ending.
pub(crate) proof fn lemma_end_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        0 < m <= a.len(),
        ending(h, cfg, l, a.take(m)),
        forall|i: int| 0 <= i < m ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a.take(m)) + ended_for(h, cfg, l, a.take(m), false)),
    decreases a.len(),
{
    let b = a.drop_last();
    if a.len() == m {
        assert(a.take(m) =~= a);
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_not_ended(h, cfg, l, b);
    } else {
        assert(b.take(m) =~= a.take(m));
        assert forall|i: int| 0 <= i < m implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_end_first(h, cfg, l, b, m);
    }
}

proof fn lemma_not_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, false) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_not_ended(h, cfg, l, b);
        assert(a.take(a.len() as int) =~= a);
    }
}

/// The least of the closing periods that the cuts of a packet give is no longer than the whole packet's.
pub(crate) proof fn lemma_upto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        kept_upto(h, cfg, l, a, n, false) <= kept_for(h, cfg, l, a, false),
    decreases n,
{
    if n > 0 {
        lemma_upto_low(h, cfg, l, a, (n - 1) as nat);
    }
}

/// The closing period was waited out from the CONNECTION_CLOSE's packet on (`lasted_for`).
pub(crate) proof fn lemma_by_lasted_for(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int)
    requires
        0 <= s < a.len(),
        ending(h, cfg, m, a.take(s + 1)),
        forall|i: int| 0 <= i < s + 1 ==> !ending(h, cfg, m, #[trigger] a.take(i)),
        time_of(h, a.take(s + 1)) + ended_for(h, cfg, m, a.take(s + 1), false) <= time_of(h, a),
    ensures
        gone_ok(h, cfg, m, a),
{
    hide(ending);
    lemma_end_first(h, cfg, m, a, s + 1);
    lemma_over(h, cfg, m, a, time_of(h, a.take(s + 1)) + ended_for(h, cfg, m, a.take(s + 1), false));

}

/// The end is over: the clause's first ground.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_over(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, t: int)
    requires
        end_at(h, cfg, m, a, false) == Some(t),
        t <= time_of(h, a),
    ensures
        gone_ok(h, cfg, m, a),
{
}

/// The road: from the first `k` acts on the connection stays on the path it was on then, and does not forget it. Of a connection to one
/// address it is so (`lemma_home_stays`); of one that moved it says that nothing after its last live act took it elsewhere.
#[verifier::opaque]
pub open spec fn stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int) -> bool {
    &&& forall|n: int| k <= n <= a.len() ==> current_path(h, cfg, l, #[trigger] a.take(n)) == current_path(h, cfg, l, a.take(k))
    &&& forall|v: int| k <= v < a.len() ==> #[trigger] a[v] != (Act::Dropped { to: current_path(h, cfg, l, a.take(k)) })
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_home_stays(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, k: int, x: Addr)
    requires
        0 < k <= a.len(),
        homebody(h, a, x),
        a[0] is Opened || a[0] is Refused,
    ensures
        stays(h, cfg, m, a, k),
{
    reveal(stays);
    assert forall|n: int| k <= n <= a.len() implies current_path(h, cfg, m, #[trigger] a.take(n)) == x by {
        let f = a.take(n);
        assert(homebody(h, f, x)) by {
            lemma_home_take(h, f, a, x);
        }
        assert(f[0] == a[0]);
        lemma_home_path(h, cfg, m, f, x);
    }
    assert(current_path(h, cfg, m, a.take(k)) == x);
    assert forall|v: int| k <= v < a.len() implies #[trigger] a[v] != (Act::Dropped { to: x }) by {
        reveal(homebody);
        assert(home_act(h, a[v], x));
    }
}

/// Acts that take nothing in and send nothing but a close leave the closing period as it was, while the path stays.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_kept_stays(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, k: int, n: int)
    requires
        0 < k <= n <= a.len(),
        stays(h, cfg, m, a, k),
        forall|v: int| k <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls),
    ensures
        kept_for(h, cfg, m, a.take(n), false) == kept_for(h, cfg, m, a.take(k), false),
{
    let (b, f) = (a.take(k), a.take(n));
    let x = current_path(h, cfg, m, b);
    assert(current_path(h, cfg, m, f) == x && (forall|v: int| k <= v < a.len() ==> #[trigger] a[v] != (Act::Dropped { to: x }))) by {
        reveal(stays);
    }
    crate::gone_moved::lemma_moved_still(h, cfg, m, a, k, n, x);
    assert(three_ptos(h, cfg, m, f) == three_ptos(h, cfg, m, b)) by {
        lemma_three(h, cfg, m, f, x);
        lemma_three(h, cfg, m, b, x);
    }
}

/// ... of a connection to one address.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_same_kept(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, k: int, n: int, x: Addr)
    requires
        0 < k <= n <= a.len(),
        homebody(h, a, x),
        a[0] is Opened || a[0] is Refused,
        forall|v: int| k <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls),
    ensures
        kept_for(h, cfg, m, a.take(n), false) == kept_for(h, cfg, m, a.take(k), false),
{
    lemma_home_stays(h, cfg, m, a, k, x);
    lemma_kept_stays(h, cfg, m, a, k, n);
}

/// ... or by the round trip as it was after that packet's datagram, which is no shorter (`lasted_at`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_by_lasted_at(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int, n: int)
    requires
        0 < s < n <= a.len(),
        a[s] is Opened,
        ending(h, cfg, m, a.take(s + 1)),
        forall|i: int| 0 <= i < s + 1 ==> !ending(h, cfg, m, #[trigger] a.take(i)),
        time_of(h, a.take(s + 1)) <= time_of(h, a.take(n)),
        time_of(h, a.take(n)) + kept_for(h, cfg, m, a.take(n), false) <= time_of(h, a),
        kept_for(h, cfg, m, a.take(n), false) == kept_for(h, cfg, m, a.take(s + 1), false),
    ensures
        gone_ok(h, cfg, m, a),
{
    hide(ending);
    let b = a.take(s + 1);
    assert(b.last() == a[s]);
    assert(ended_for(h, cfg, m, b, false) <= kept_for(h, cfg, m, b, false)) by {
        lemma_upto_low(h, cfg, m, b, b.last()->Opened_p.frames.len());
    }
    lemma_end_first(h, cfg, m, a, s + 1);
    lemma_over(h, cfg, m, a, time_of(h, b) + ended_for(h, cfg, m, b, false));

}

/// The acts before `Gone` of such a life: at one address, the first a packet, and the clock only went on.
pub(crate) proof fn lemma_before(h: Seq<Ev>, m: Life, x: Addr)
    requires
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 1,
    ensures
        ({
            let a = m.acts.drop_last();
            &&& homebody(h, a, x)
            &&& a[0] is Opened || a[0] is Refused
        }),
{
    let a = m.acts.drop_last();
    assert(homebody(h, a, x)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < a.len() implies home_act(h, #[trigger] a[v], x) by {
            assert(a[v] == m.acts[v]);
        }
    }
    assert(a[0] == m.acts[0]);
}

/// What `took_far` and the end say of the acts.
proof fn lemma_last_open(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int)
    requires
        took_far(a, s),
        ending(h, cfg, m, a.take(s + 1)),
        forall|i: int| 0 <= i <= s ==> !ending(h, cfg, m, #[trigger] a.take(i + 0)),
    ensures
        forall|v: int| s + 1 <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls),
        forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) ==> s < n,
        ending(h, cfg, m, a.take(s + 1)),
        forall|i: int| 0 <= i < s + 1 ==> !ending(h, cfg, m, #[trigger] a.take(i)),
{
    hide(ending);
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    assert(live_act(a[s]));
    assert forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) implies s < n by {
        if n <= s {
            assert(works_on(a, n));
        }
    }
    assert forall|i: int| 0 <= i < s + 1 implies !ending(h, cfg, m, #[trigger] a.take(i)) by {
        assert(!ending(h, cfg, m, a.take(i + 0)));
    }
}

/// The first acts of those before `Gone` are no later than all of them.
pub(crate) proof fn lemma_no_later(h: Seq<Ev>, m: Life, n: int, k: int)
    requires
        one_clock(h),
        clocked(h, m),
        0 < n <= k < m.acts.len(),
    ensures
        time_of(h, m.acts.drop_last().take(n)) <= time_of(h, m.acts.drop_last().take(k)),
{
    assert(m.acts.drop_last().take(n) =~= m.acts.take(n));
    assert(m.acts.drop_last().take(k) =~= m.acts.take(k));
    lemma_time_on(h, m, n, k);
}

/// The wait for the client had run out (`waited_at`), and the path stayed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waited_stays(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 1,
        0 <= s < n <= m.acts.len() - 1,
        stays(h, cfg, m, m.acts.drop_last(), s + 1),
        forall|v: int| s + 1 <= v < m.acts.len() - 1 ==> !live_act(#[trigger] m.acts.drop_last()[v]) && !(m.acts.drop_last()[v] is Tls),
        waited_at(h, cfg, m, m.acts.drop_last(), n),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    lemma_no_later(h, m, n, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
    let x = current_path(h, cfg, m, a.take(s + 1));
    assert(current_path(h, cfg, m, a.take(n)) == x && current_path(h, cfg, m, a.take(a.len() as int)) == x && (forall|v: int|
        s + 1 <= v < a.len() ==> #[trigger] a[v] != (Act::Dropped { to: x }))) by {
        reveal(stays);
    }
    crate::gone_moved::lemma_moved_late(h, cfg, m, a, n);
}

/// ... of a connection to one address.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_by_waited(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 1,
        homebody(h, m.acts.drop_last(), x),
        m.acts.drop_last()[0] is Opened || m.acts.drop_last()[0] is Refused,
        0 <= s < n <= m.acts.len() - 1,
        forall|v: int| s + 1 <= v < m.acts.len() - 1 ==> !live_act(#[trigger] m.acts.drop_last()[v]) && !(m.acts.drop_last()[v] is Tls),
        waited_at(h, cfg, m, m.acts.drop_last(), n),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    lemma_home_stays(h, cfg, m, m.acts.drop_last(), s + 1, x);
    lemma_waited_stays(h, cfg, m, s, n);
}

/// Of the whole life of a connection to `x`, its clock reads in order.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_packet(h: Seq<Ev>, cfg: SpecConfig, m: Life, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, m),
        closed_by_packet(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        // its numbers are used up: the clause's own ground
        return;
    }
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] packet_close_at(h, cfg, m, a, at, s);
    lemma_took_it(h, cfg, m, s);
    lemma_before(h, m, x);
    assert(took_far(a, s));
    lemma_home_stays(h, cfg, m, a, s + 1, x);
    lemma_packet_cases(h, cfg, m, s);
}

/// `took_whole` of that packet.
proof fn lemma_took_it(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        !spent(h, cfg, m, m.acts.drop_last()),
        m.acts.len() > 0 && m.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, m),
        packet_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
    ensures
        ({
            let a = m.acts.drop_last();
            lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
{
    let a = m.acts.drop_last();
    assert(took_far(a, s));
}

/// The three ways `gone_took` leaves it.
#[verifier::spinoff_prover]
proof fn lemma_packet_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        one_clock(h),
        clocked(h, m),
        stays(h, cfg, m, m.acts.drop_last(), s + 1),
        m.acts.len() > 0 && m.acts.last() is Gone,
        packet_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
        ({
            let a = m.acts.drop_last();
            lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    assert(took_far(a, s) && ending(h, cfg, m, a.take(s + 1)));
    assert(forall|i: int| 0 <= i <= s ==> !ending(h, cfg, m, #[trigger] a.take(i + 0)));
    lemma_last_open(h, cfg, m, a, s);
    if lasted_for(h, cfg, m, a, s + 1) {
        lemma_by_lasted_for(h, cfg, m, a, s);
    } else if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_waited_stays(h, cfg, m, s, n);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_no_later(h, m, s + 1, n);
        lemma_kept_stays(h, cfg, m, a, s + 1, n);
        lemma_by_lasted_at(h, cfg, m, a, s, n);
    }
}

// =====================================================================================================================
// Our close
// =====================================================================================================================

/// The act in which the first close of ours went out.
proof fn lemma_first_close(h: Seq<Ev>, a: Seq<Act>) -> (i: int)
    requires
        closed_by_us(h, a) is Some,
    ensures
        0 <= i < a.len() && a[i] is Sent,
        closed_by_us(h, a.take(i)) is None,
        closed_by_us(h, a.take(i + 1)) is Some,
    decreases a.len(),
{
    let b = a.drop_last();
    if closed_by_us(h, b) is Some {
        let i = lemma_first_close(h, b);
        assert(b.take(i) =~= a.take(i));
        assert(b.take(i + 1) =~= a.take(i + 1));
        i
    } else {
        let i = a.len() - 1;
        assert(a.take(i) =~= b);
        assert(a.take(i + 1) =~= a);
        i
    }
}

/// The first of the first acts after which the connection was ending.
pub(crate) proof fn lemma_first_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int) -> (m: int)
    requires
        0 <= k <= a.len(),
        ending(h, cfg, l, a.take(k)),
    ensures
        0 <= m <= k,
        ending(h, cfg, l, a.take(m)),
        forall|i: int| 0 <= i < m ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    decreases k,
{
    hide(ending);
    if exists|i: int| 0 <= i < k && ending(h, cfg, l, #[trigger] a.take(i)) {
        let i = choose|i: int| 0 <= i < k && ending(h, cfg, l, #[trigger] a.take(i));
        lemma_first_end(h, cfg, l, a, i)
    } else {
        k
    }
}

/// The first end was no later than the time `lasted_at` counts from: the close went out at that time.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_end_time(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, n: int) -> (e: int)
    requires
        0 < n <= a.len(),
        closed_by_us(h, a) is Some,
        forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Sent && closed_by_us(h, a.take(i)) is None ==> time_of(h, a.take(i)) == time_of(
            h,
            a.take(n),
        ),
        forall|i: int, j: int| 0 < i <= j <= a.len() ==> time_of(h, #[trigger] a.take(i)) <= time_of(h, #[trigger] a.take(j)),
        !ending(h, cfg, m, a.take(0)),
    ensures
        0 < e <= a.len(),
        ending(h, cfg, m, a.take(e)),
        forall|i: int| 0 <= i < e ==> !ending(h, cfg, m, #[trigger] a.take(i)),
        time_of(h, a.take(e)) <= time_of(h, a.take(n)),
{
    let i = lemma_first_close(h, a);
    assert(ending(h, cfg, m, a.take(i + 1)));
    let e = lemma_first_end(h, cfg, m, a, i + 1);
    if e > n {
        lemma_sent_time(h, a, i, n);
        assert(time_of(h, a.take(e)) <= time_of(h, a.take(i + 1)));
    }
    e
}

/// The datagram `i`, sent after `n` acts at their time, leaves the clock there.
proof fn lemma_sent_time(h: Seq<Ev>, a: Seq<Act>, i: int, n: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent,
        time_of(h, a.take(i)) == time_of(h, a.take(n)),
    ensures
        time_of(h, a.take(i + 1)) == time_of(h, a.take(n)),
{
    assert(a.take(i + 1).drop_last() =~= a.take(i));
    assert(a.take(i + 1).last() == a[i]);
}

/// `lasted_at` of a connection that we closed.
#[verifier::spinoff_prover]
proof fn lemma_ours_lasted(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int, at: int)
    requires
        one_clock(h),
        clocked(h, m),
        stays(h, cfg, m, m.acts.drop_last(), s + 1),
        m.acts.len() > 1,
        ({
            let a = m.acts.drop_last();
            &&& server_close_at(h, cfg, m, a, at, s)
            &&& 0 <= s < n <= a.len()
            &&& lasted_at(h, cfg, m, a, n)
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    assert forall|i: int, j: int| 0 < i <= j <= a.len() implies time_of(h, #[trigger] a.take(i)) <= time_of(h, #[trigger] a.take(j)) by {
        if j < m.acts.len() {
            assert(a.take(i) =~= m.acts.take(i) && a.take(j) =~= m.acts.take(j));
            lemma_time_on(h, m, i, j);
        }
    }
    assert(forall|v: int| s + 1 <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls)) by {
        lemma_quiet_after(a, s);
    }
    assert(!ending(h, cfg, m, a.take(0))) by {
        let z: int = 0;
        assert(!ending(h, cfg, m, a.take(z + 0)));
    }
    let e = lemma_end_time(h, cfg, m, a, n);
    assert(e > s) by {
        if e <= s {
            assert(!ending(h, cfg, m, a.take(e + 0)));
        }
    }
    assert(kept_for(h, cfg, m, a.take(e), false) == kept_for(h, cfg, m, a.take(n), false)) by {
        lemma_kept_stays(h, cfg, m, a, s + 1, e);
        lemma_kept_stays(h, cfg, m, a, s + 1, n);
    }
    lemma_ended_by(h, cfg, m, a, e, n);
}

proof fn lemma_quiet_after(a: Seq<Act>, s: int)
    requires
        spoke_last(a, s),
    ensures
        forall|v: int| s + 1 <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls),
{
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
}

/// The period from the first end on was over before the time `a` reached.
pub(crate) proof fn lemma_ended_by(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, e: int, n: int)
    requires
        0 < e <= a.len(),
        ending(h, cfg, m, a.take(e)),
        forall|i: int| 0 <= i < e ==> !ending(h, cfg, m, #[trigger] a.take(i)),
        time_of(h, a.take(e)) <= time_of(h, a.take(n)),
        kept_for(h, cfg, m, a.take(e), false) == kept_for(h, cfg, m, a.take(n), false),
        time_of(h, a.take(n)) + kept_for(h, cfg, m, a.take(n), false) <= time_of(h, a),
    ensures
        gone_ok(h, cfg, m, a),
{
    hide(ending);
    let b = a.take(e);
    crate::closing_period::lemma_closed_bound(h, cfg, m, b, false);
    assert(ended_for(h, cfg, m, b, false) <= kept_for(h, cfg, m, b, false)) by {
        if b.last() is Opened {
            lemma_upto_low(h, cfg, m, b, b.last()->Opened_p.frames.len());
        }
    }
    lemma_end_first(h, cfg, m, a, e);
    lemma_over(h, cfg, m, a, time_of(h, b) + ended_for(h, cfg, m, b, false));

}

/// Of the whole life of a connection to `x` that we closed.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_ours(h: Seq<Ev>, cfg: SpecConfig, m: Life, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        gone_kept(h, cfg, m),
        closed_by_server(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        // its numbers are used up: the clause's own ground
        return;
    }
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] server_close_at(h, cfg, m, a, at, s);
    assert(spoke_last(a, s));
    assert(exists|s: int| #[trigger] spoke_last(a, s));
    lemma_before(h, m, x);
    lemma_home_stays(h, cfg, m, a, s + 1, x);
    lemma_ours_cases(h, cfg, m, s);
}

#[verifier::spinoff_prover]
proof fn lemma_ours_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        one_clock(h),
        clocked(h, m),
        stays(h, cfg, m, m.acts.drop_last(), s + 1),
        m.acts.len() > 0 && m.acts.last() is Gone,
        server_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
        ({
            let a = m.acts.drop_last();
            (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    assert(spoke_last(a, s));
    assert(0 <= s < a.len() && live_act(a[s]));
    lemma_quiet_after(a, s);
    assert forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) implies s < n by {
        if n <= s {
            assert(works_on(a, n));
        }
    }
    if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_waited_stays(h, cfg, m, s, n);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_ours_lasted(h, cfg, m, s, n, at);
    }
}

/// A connection that may have moved, ended by a packet of the client's: the premise is the road from that packet on.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_packet(h: Seq<Ev>, cfg: SpecConfig, m: Life)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 0 && m.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, m),
        closed_by_packet(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
        forall|s: int| #[trigger] packet_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s) ==> stays(h, cfg, m, m.acts.drop_last(), s + 1),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        // its numbers are used up: the clause's own ground
        return;
    }
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] packet_close_at(h, cfg, m, a, at, s);
    lemma_took_it(h, cfg, m, s);
    lemma_packet_cases(h, cfg, m, s);
}

/// ... and by a close of ours.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_ours(h: Seq<Ev>, cfg: SpecConfig, m: Life)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 0 && m.acts.last() is Gone,
        gone_kept(h, cfg, m),
        closed_by_server(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
        forall|s: int| #[trigger] server_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s) ==> stays(h, cfg, m, m.acts.drop_last(), s + 1),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        // its numbers are used up: the clause's own ground
        return;
    }
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] server_close_at(h, cfg, m, a, at, s);
    assert(spoke_last(a, s));
    assert(exists|s: int| #[trigger] spoke_last(a, s));
    lemma_ours_cases(h, cfg, m, s);
}

/// ... and by a close of ours.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_ours(h: Seq<Ev>, cfg: SpecConfig, m: Life)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 0 && m.acts.last() is Gone,
        gone_kept(h, cfg, m),
        closed_by_server(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
        forall|s: int| #[trigger] server_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s) ==> stays(h, cfg, m, m.acts.drop_last(), s + 1),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        return;
    }
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] server_close_at(h, cfg, m, a, at, s);
    assert(spoke_last(a, s));
    assert(exists|s: int| #[trigger] spoke_last(a, s));
    lemma_ours_cases(h, cfg, m, s);
}

} // verus!

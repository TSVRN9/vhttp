//! `master::gone_ok`, the clause, of a connection to one address that a CONNECTION_CLOSE ended (RFC 9000 §10.2): it is kept for three PTOs,
//! which is the closing period that `end_at` names (`gone_kept`, `gone_took`). The client's close (`closed_plainly`): it came as the first packet
//! of its datagram and nothing had ended the connection before it. Ours (`closed_by_server`): a close of ours went out to a client that had
//! proved its address, and nothing had ended the connection before the last thing it did while open.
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
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;

verus! {

/// Act `x` took a packet with a CONNECTION_CLOSE of the client's.
pub open spec fn closes_there(x: Act) -> bool {
    x matches Act::Opened { p, .. } && exists|k: int| 0 <= k < p.frames.len() && (#[trigger] p.frames[k]) is ConnectionClose
}

/// The last thing the connection did while open was to take the client's CONNECTION_CLOSE, in the first packet of its datagram (`took_last`),
/// nothing having ended it before; and no other ground of a drop is there.
pub open spec fn closed_plainly(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] plain_close_at(h, cfg, l, a, at, s)
}

/// ... act `s` of `a` is that packet.
pub open spec fn plain_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& took_last(a, s)
    &&& closes_there(a[s]) && !asks_retire(a[s]) && !token_came(h, a, at) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

/// We closed: a close of ours went out, the client had proved its address, and nothing had ended the connection before the last thing it did
/// while open (`spoke_last`, or `took_last` where that packet ended it); and no other ground of a drop is there.
pub open spec fn closed_by_server(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] server_close_at(h, cfg, l, a, at, s)
}

/// ... act `s` of `a` is that last thing.
pub open spec fn server_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& spoke_last(a, s) || took_last(a, s) && !asks_retire(a[s]) && ending(h, cfg, l, a.take(s + 1))
    &&& closed_by_us(h, a) is Some && !unproved(a) && !token_came(h, a, at) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

/// A CONNECTION_CLOSE among the frames is found.
proof fn lemma_close_found(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
        fs[i].f is ConnectionClose,
    ensures
        last_close(fs) is Some,
    decreases fs.len(),
{
    if !(fs.last().f is ConnectionClose) {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_close_found(fs.drop_last(), i);
    }
}

/// So the connection is ending once that packet is taken.
proof fn lemma_their_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int)
    requires
        0 <= s < a.len(),
        closes_there(a[s]),
    ensures
        ending(h, cfg, l, a.take(s + 1)),
{
    let b = a.take(s + 1);
    assert(b.drop_last() =~= a.take(s));
    assert(b.last() == a[s]);
    let (at, p) = (a[s]->Opened_at, a[s]->Opened_p);
    let k = choose|k: int| 0 <= k < p.frames.len() && (#[trigger] p.frames[k]) is ConnectionClose;
    let new = frs(p.kind, p.pn, time_of(h, b), ev_peer(h[at]), p.frames);
    assert(frames_in(h, b) == frames_in(h, a.take(s)) + new);
    let i = frames_in(h, a.take(s)).len() + k;
    assert(frames_in(h, b)[i] == new[k]);
    assert(new[k].f == p.frames[k]);
    lemma_close_found(frames_in(h, b), i);
    assert(closed_by_them(h, b));
}

/// `end_at` tells of the first acts after which the connection was ending.
proof fn lemma_end_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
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
proof fn lemma_upto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        kept_upto(h, cfg, l, a, n, false) <= kept_for(h, cfg, l, a, false),
    decreases n,
{
    if n > 0 {
        lemma_upto_low(h, cfg, l, a, (n - 1) as nat);
    }
}

/// The closing period was waited out from the CONNECTION_CLOSE's packet on (`lasted_for`).
proof fn lemma_by_lasted_for(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int)
    requires
        0 <= s < a.len(),
        ending(h, cfg, m, a.take(s + 1)),
        forall|i: int| 0 <= i < s + 1 ==> !ending(h, cfg, m, #[trigger] a.take(i)),
        time_of(h, a.take(s + 1)) + ended_for(h, cfg, m, a.take(s + 1), false) <= time_of(h, a),
    ensures
        gone_ok(h, cfg, m, a),
{
    hide(ending);
    hide(end_at);
    hide(ended_for);
    lemma_end_first(h, cfg, m, a, s + 1);
}

/// Acts that take nothing in and send nothing but a close leave the closing period as it was.
#[verifier::spinoff_prover]
proof fn lemma_same_kept(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, k: int, n: int, x: Addr)
    requires
        0 < k <= n <= a.len(),
        homebody(h, a, x),
        a[0] is Opened || a[0] is Refused,
        forall|v: int| k <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls),
    ensures
        kept_for(h, cfg, m, a.take(n), false) == kept_for(h, cfg, m, a.take(k), false),
{
    let (b, f) = (a.take(k), a.take(n));
    lemma_still(h, cfg, m, a, k, n, x);
    assert(current_path(h, cfg, m, f) == x && current_path(h, cfg, m, b) == x) by {
        assert(homebody(h, f, x) && homebody(h, b, x)) by {
            lemma_home_take(h, f, a, x);
            lemma_home_take(h, b, a, x);
        }
        assert(f[0] == a[0] && b[0] == a[0]);
        lemma_home_path(h, cfg, m, f, x);
        lemma_home_path(h, cfg, m, b, x);
    }
    assert(three_ptos(h, cfg, m, f) == three_ptos(h, cfg, m, b)) by {
        lemma_three(h, cfg, m, f, x);
        lemma_three(h, cfg, m, b, x);
    }
}

/// ... or by the round trip as it was after that packet's datagram, which is no shorter (`lasted_at`).
#[verifier::spinoff_prover]
proof fn lemma_by_lasted_at(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int, n: int)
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
    hide(end_at);
    hide(kept_for);
    hide(kept_upto);
    hide(time_of);
    let b = a.take(s + 1);
    assert(b.last() == a[s]);
    assert(ended_for(h, cfg, m, b, false) <= kept_for(h, cfg, m, b, false)) by {
        lemma_upto_low(h, cfg, m, b, b.last()->Opened_p.frames.len());
    }
    lemma_end_first(h, cfg, m, a, s + 1);
}

/// The acts before `Gone` of such a life: at one address, the first a packet, and the clock only went on.
proof fn lemma_before(h: Seq<Ev>, m: Life, x: Addr)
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

/// What `took_last` and the close say of the acts.
proof fn lemma_last_open(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, s: int)
    requires
        took_last(a, s),
        closes_there(a[s]),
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
    lemma_their_close(h, cfg, m, a, s);
    assert forall|i: int| 0 <= i < s + 1 implies !ending(h, cfg, m, #[trigger] a.take(i)) by {
        assert(!ending(h, cfg, m, a.take(i + 0)));
    }
}

/// The first acts of those before `Gone` are no later than all of them.
proof fn lemma_no_later(h: Seq<Ev>, m: Life, n: int, k: int)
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

/// The wait for the client had run out (`waited_at`).
proof fn lemma_by_waited(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        m.acts.len() > 1,
        homebody(h, m.acts.drop_last(), x),
        0 <= s < n <= m.acts.len() - 1,
        forall|v: int| s + 1 <= v < m.acts.len() - 1 ==> !live_act(#[trigger] m.acts.drop_last()[v]) && !(m.acts.drop_last()[v] is Tls),
        waited_at(h, cfg, m, m.acts.drop_last(), n),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    lemma_no_later(h, m, n, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
    assert(a[0] == m.acts[0]);
    lemma_gone_late(h, cfg, m, a, n, x);
}

/// Of the whole life of a connection to `x`, its clock reads in order.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_closed(h: Seq<Ev>, cfg: SpecConfig, m: Life, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        gone_took(h, cfg, m),
        closed_plainly(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] plain_close_at(h, cfg, m, a, at, s);
    lemma_took_it(h, cfg, m, s);
    lemma_plain_cases(h, cfg, m, s, x);
}

/// `gone_took` of that packet.
proof fn lemma_took_it(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        m.acts.len() > 0 && m.acts.last() is Gone,
        gone_took(h, cfg, m),
        plain_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
    ensures
        ({
            let a = m.acts.drop_last();
            lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
{
    let a = m.acts.drop_last();
    assert(took_last(a, s));
}

/// The three ways `gone_took` leaves it.
#[verifier::spinoff_prover]
proof fn lemma_plain_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        plain_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
        ({
            let a = m.acts.drop_last();
            lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let a = m.acts.drop_last();
    assert(took_last(a, s) && closes_there(a[s]));
    assert(forall|i: int| 0 <= i <= s ==> !ending(h, cfg, m, #[trigger] a.take(i + 0)));
    lemma_before(h, m, x);
    lemma_last_open(h, cfg, m, a, s);
    if lasted_for(h, cfg, m, a, s + 1) {
        lemma_by_lasted_for(h, cfg, m, a, s);
    } else if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_by_waited(h, cfg, m, s, n, x);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_no_later(h, m, s + 1, n);
        lemma_same_kept(h, cfg, m, a, s + 1, n, x);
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
proof fn lemma_first_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int) -> (m: int)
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
proof fn lemma_end_time(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, n: int) -> (e: int)
    requires
        0 < n <= a.len(),
        closed_by_us(h, a) is Some,
        !unproved(a),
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
        assert(a[i] is Sent);
        assert(time_of(h, a.take(i)) == time_of(h, a.take(n)));
        assert(a.take(i + 1).drop_last() =~= a.take(i));
        assert(a.take(i + 1).last() == a[i]);
        assert(time_of(h, a.take(i + 1)) == time_of(h, a.take(i)));
        assert(time_of(h, a.take(e)) <= time_of(h, a.take(i + 1)));
    }
    e
}

/// `lasted_at` of a connection that we closed.
#[verifier::spinoff_prover]
proof fn lemma_ours_lasted(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, n: int, at: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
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
    lemma_before(h, m, x);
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
        lemma_same_kept(h, cfg, m, a, s + 1, e, x);
        lemma_same_kept(h, cfg, m, a, s + 1, n, x);
    }
    lemma_ended_by(h, cfg, m, a, e, n);
}

proof fn lemma_quiet_after(a: Seq<Act>, s: int)
    requires
        spoke_last(a, s) || took_last(a, s),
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
proof fn lemma_ended_by(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, e: int, n: int)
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
    hide(end_at);
    hide(kept_for);
    hide(kept_upto);
    hide(time_of);
    let b = a.take(e);
    assert(ended_for(h, cfg, m, b, false) <= kept_for(h, cfg, m, b, false)) by {
        if b.last() is Opened {
            lemma_upto_low(h, cfg, m, b, b.last()->Opened_p.frames.len());
        }
    }
    lemma_end_first(h, cfg, m, a, e);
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
        gone_took(h, cfg, m),
        closed_by_server(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] server_close_at(h, cfg, m, a, at, s);
    lemma_ours_ways(h, cfg, m, s);
    lemma_ours_cases(h, cfg, m, s, x);
}

/// `gone_kept` or `gone_took` of that act.
proof fn lemma_ours_ways(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int)
    requires
        m.acts.len() > 0 && m.acts.last() is Gone,
        gone_kept(h, cfg, m),
        gone_took(h, cfg, m),
        server_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
    ensures
        ({
            let a = m.acts.drop_last();
            took_last(a, s) && ending(h, cfg, m, a.take(s + 1)) && lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (
            exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
{
    let a = m.acts.drop_last();
    if spoke_last(a, s) {
        assert(exists|s: int| #[trigger] spoke_last(a, s));
    } else {
        assert(took_last(a, s));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ours_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, s: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        server_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, s),
        ({
            let a = m.acts.drop_last();
            took_last(a, s) && ending(h, cfg, m, a.take(s + 1)) && lasted_for(h, cfg, m, a, s + 1) || (exists|n: int| #[trigger] waited_at(h, cfg, m, a, n)) || (
            exists|n: int| #[trigger] lasted_at(h, cfg, m, a, n))
        }),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    assert(spoke_last(a, s) || took_last(a, s));
    assert(0 <= s < a.len() && live_act(a[s]));
    lemma_before(h, m, x);
    lemma_quiet_after(a, s);
    assert forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) implies s < n by {
        if n <= s {
            assert(works_on(a, n));
        }
    }
    if took_last(a, s) && ending(h, cfg, m, a.take(s + 1)) && lasted_for(h, cfg, m, a, s + 1) {
        assert forall|i: int| 0 <= i < s + 1 implies !ending(h, cfg, m, #[trigger] a.take(i)) by {
            assert(!ending(h, cfg, m, a.take(i + 0)));
        }
        lemma_by_lasted_for(h, cfg, m, a, s);
    } else if exists|n: int| #[trigger] waited_at(h, cfg, m, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_by_waited(h, cfg, m, s, n, x);
    } else {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, m, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        lemma_ours_lasted(h, cfg, m, s, n, at, x);
    }
}

} // verus!

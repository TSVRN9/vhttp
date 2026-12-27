//! When a life's packets came (master.rs `this_turns`, `held_back`): each was taken in the turn its datagram came in, or is a
//! 1-RTT packet kept until the handshake completed, which it did in the turn that took it; and TLS drew in a turn, not at boot.
//!
//! A turn is a clock read, a draw right after it, and at most one datagram after that; a unit that takes packets takes the
//! draw's second half, which only the first after the draw can (`turn_at`). So the last clock read of the life is the turn's
//! (`lemma_last_tick`), and a datagram kept from before came before it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::heard_fold::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::theorem::*;
use crate::tp_ids::*;
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::done_at;
use quictls::api_spec::qs_late::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::tls_fold;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;

verus! {

/// What `act_ok` asks of a life's first act: a client's Initial, which names the ID that the life goes by (RFC 9000 §7.2).
pub open spec fn begins(h: Seq<Ev>, l: Life, x: Act) -> bool {
    match x {
        Act::Opened { at, p, .. } | Act::Refused { at, p, .. } => p.kind is Initial && l.odcid.len() >= 8 && dcid_of(ev_data(h[at])) == Some(
            l.odcid,
        ) && p.dcid == l.odcid,
        _ => false,
    }
}

/// The parameters a life sends name the IDs of the datagram that began it.
pub open spec fn first_ids(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act) -> bool {
    match x {
        Act::Opened { at, .. } | Act::Refused { at, .. } => ids_told(h, cfg, l.tp, l.odcid, at),
        _ => true,
    }
}

/// Act `x`, after `a`, came when `act_ok` has it: a packet in this turn or held back, a call of TLS with a turn's draw.
pub open spec fn came(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    &&& a.len() == 0 ==> begins(h, l, x) && first_ids(h, cfg, l, x)
    &&& match x {
        // before its first clock read a life has one datagram
        Act::Opened { at, p, .. } | Act::Refused { at, p, .. } => 0 <= at < h.len() && h[at] is Recv && (this_turns(h, a, at) || held_back(
            h, cfg, l, a, at, p)) && (last_tick(a) is None ==> at == born(l)),
        Act::Tls { rand, .. } => 0 <= rand < h.len() && h[rand] is Rand && tick_of(h, rand) > 0,
        _ => true,
    }
}

#[verifier::opaque]
pub open spec fn all_came(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& l.acts.len() > 0
    &&& forall|i: int| 0 <= i < l.acts.len() ==> came(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
}

pub proof fn lemma_came_ticks(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        all_came(h, cfg, l),
    ensures
        forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tls { rand, .. } ==> tick_of(h, rand) > 0),
{
    reveal(all_came);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Tls { rand, .. } ==> tick_of(h, rand) > 0) by {
        assert(came(h, cfg, l, l.acts.take(i), l.acts[i]));
    }
}

/// `h[r]` is the draw of the turn that is on, whose datagram, if one comes, is still to come.
pub open spec fn turn_at(h: Seq<Ev>, r: int) -> bool {
    &&& 2 <= r < h.len() && h[r] is Rand && h[r - 1] is Clock
    &&& forall|i: int| r < i < h.len() ==> !(#[trigger] h[i] is Clock) && !(h[i] is Recv)
}

pub proof fn lemma_turn_at(h: Seq<Ev>, u: Unit, at: (int, int))
    requires
        h.len() > 0 && h[0] is Start,
        drew_at(h, u, at),
        u is Datagram || u is Pump,
    ensures
        turn_at(h, at.0),
{
    let rnd = if u is Datagram { u->Datagram_rnd } else { u->Pump_rnd };
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>|
        half_at(h, at.0, false, p) && #[trigger] drawn_pool(p2, p) && rnd == crate::io::rand_of(p2);
    assert(half_at(h, at.0, false, p));
}

// ---- clocks --------------------------------------------------------------------------------------------------------------

pub proof fn lemma_tick_same(h: Seq<Ev>, h2: Seq<Ev>, at: int)
    requires
        h.is_prefix_of(h2),
        at < h.len(),
    ensures
        tick_of(h2, at) == tick_of(h, at),
    decreases at,
{
    if at > 0 {
        assert(h2[at] == h[at]);
        if !(h[at] is Clock) {
            lemma_tick_same(h, h2, at - 1);
        }
    }
}

/// The last clock read at or before `at` is `c`.
pub proof fn lemma_tick_at(h: Seq<Ev>, c: int, at: int)
    requires
        0 < c <= at,
        h[c] is Clock,
        forall|i: int| c < i <= at ==> !(#[trigger] h[i] is Clock),
    ensures
        tick_of(h, at) == c,
    decreases at,
{
    if at > c {
        lemma_tick_at(h, c, at - 1);
    }
}

/// The last tick is an act, and no tick comes after it.
pub proof fn lemma_tick_last(a: Seq<Act>)
    ensures
        match last_tick(a) {
            Some(t) => exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: t }) && forall|k: int| i < k < a.len() ==> !(
            #[trigger] a[k] is Tick),
            None => forall|k: int| 0 <= k < a.len() ==> !(#[trigger] a[k] is Tick),
        },
    decreases a.len(),
{
    if a.len() > 0 && !(a.last() is Tick) {
        let b = a.drop_last();
        lemma_tick_last(b);
        if let Some(t) = last_tick(b) {
            let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == (Act::Tick { at: t }) && forall|k: int| i < k < b.len() ==> !(
            #[trigger] b[k] is Tick);
            assert(a[i] == b[i]);
            assert forall|k: int| i < k < a.len() implies !(#[trigger] a[k] is Tick) by {
                if k < b.len() {
                    assert(a[k] == b[k]);
                }
            }
        } else {
            assert forall|k: int| 0 <= k < a.len() implies !(#[trigger] a[k] is Tick) by {
                if k < b.len() {
                    assert(a[k] == b[k]);
                }
            }
        }
    }
}

/// In a turn whose datagram is still to come, a life begun before saw the turn's clock read last.
#[verifier::spinoff_prover]
pub proof fn lemma_last_tick(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: int)
    requires
        ticks_ok(h, l),
        !over(l),
        all_came(h, cfg, l),
        turn_at(h, r),
    ensures
        last_tick(l.acts) == Some(r - 1),
{
    let (a, c) = (l.acts, r - 1);
    assert(h[born(l)] is Recv) by {
        reveal(all_came);
        assert(came(h, cfg, l, a.take(0), a[0]));
    }
    assert(born(l) < c);
    assert(ticked(l, c));
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: c });
    lemma_tick_last(a);
    let t = last_tick(a)->0;
    let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t }) && forall|m: int| k < m < a.len() ==> !(
    #[trigger] a[m] is Tick);
    assert(a[k] is Tick && a[i] is Tick);
    if k != i {
        assert(i < k);
        assert(c < t);
        assert(h[t] is Clock);
    }
}

/// Acts that are no tick leave the last one, and what was before it.
pub proof fn lemma_no_ticks(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Tick),
    ensures
        last_tick(b) == last_tick(a),
        last_tick(a) is Some ==> before_tick(b) == before_tick(a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a =~= c.take(a.len() as int)) by {
            assert(a =~= b.take(a.len() as int));
        }
        assert forall|i: int| a.len() <= i < c.len() implies !(#[trigger] c[i] is Tick) by {
            assert(c[i] == b[i]);
        }
        lemma_no_ticks(a, c);
        assert(!(b[b.len() - 1] is Tick));
    }
}

proof fn lemma_before_prefix(a: Seq<Act>) -> (n: int)
    ensures
        0 <= n <= a.len(),
        before_tick(a) == a.take(n),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a.take(0) =~= a);
        0
    } else if a.last() is Tick {
        assert(a.drop_last() =~= a.take(a.len() - 1));
        a.len() - 1
    } else {
        let n = lemma_before_prefix(a.drop_last());
        assert(a.drop_last().take(n) =~= a.take(n));
        n
    }
}

// ---- the handshake -------------------------------------------------------------------------------------------------------

/// TLS's run over acts whose draws `h` has is the same in a longer history.
pub proof fn lemma_tls_same(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        h.is_prefix_of(h2),
        m.tp == l.tp,
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Tls { rand, .. } ==> 0 <= rand < h.len()),
    ensures
        tls(h2, cfg, m, a) == tls(h, cfg, l, a),
    decreases a.len(),
{
    hide(spec_on_crypto);
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Tls { rand, .. } ==> 0 <= rand < h.len()) by {
            assert(a[i] == b[i]);
        }
        lemma_tls_same(h, h2, cfg, l, m, b);
        if let Act::Tls { rand, .. } = a[a.len() - 1] {
            assert(h2[rand] == h[rand]);
        }
    }
}

/// The handshake was under way at every act of a life whose connection's log says so.
#[verifier::spinoff_prover]
pub proof fn lemma_undone_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, cfg.chains, l, log),
        undone(cfg.chains, l.tp, log),
    ensures
        !hs_complete(h, cfg, l, before_tick(l.acts)),
{
    let (a, x) = (l.acts, raw(h, l.acts));
    let n = lemma_before_prefix(a);
    assert(tls_fold(cfg.chains, l.tp, x) == tls_fold(cfg.chains, l.tp, log)) by {
        reveal(told_by);
        lemma_fold_same(cfg.chains, l.tp, x, log);
    }
    lemma_tls_raw(h, cfg, l, a.take(n));
    assert(raw(h, a.take(n)) =~= x.take(n));
    if hs_complete(h, cfg, l, a.take(n)) {
        lemma_done_stays(cfg.chains, l.tp, x, n);
    }
}

// ---- a life ----------------------------------------------------------------------------------------------------------------

/// The acts there were came when they did, whatever follows.
#[verifier::spinoff_prover]
pub proof fn lemma_came_on(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        all_came(h, cfg, l),
        h.is_prefix_of(h2),
        m.tp == l.tp,
        m.odcid == l.odcid,
        l.acts.is_prefix_of(m.acts),
        forall|i: int| l.acts.len() <= i < m.acts.len() ==> came(h2, cfg, m, m.acts.take(i), #[trigger] m.acts[i]),
    ensures
        all_came(h2, cfg, m),
{
    reveal(all_came);
    let (a, b) = (l.acts, m.acts);
    assert forall|i: int| 0 <= i < b.len() implies came(h2, cfg, m, b.take(i), #[trigger] b[i]) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            assert(b.take(i) =~= a.take(i));
            assert(came(h, cfg, l, a.take(i), a[i]));
            lemma_came_same(h, h2, cfg, l, m, a, i);
        }
    }
}

/// The turn of the life's first datagram, which `this_turns` compares with before the first clock read, is as it was.
#[verifier::spinoff_prover]
proof fn lemma_birth_tick_same(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        h.is_prefix_of(h2),
        all_came(h, cfg, l),
    ensures
        l.acts[0] matches Act::Opened { at, .. } ==> tick_of(h2, at) == tick_of(h, at),
        l.acts[0] matches Act::Refused { at, .. } ==> tick_of(h2, at) == tick_of(h, at),
{
    reveal(all_came);
    assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    match l.acts[0] {
        Act::Opened { at, .. } | Act::Refused { at, .. } => {
            lemma_tick_same(h, h2, at);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_came_same(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, i: int)
    requires
        h.is_prefix_of(h2),
        m.tp == l.tp,
        m.odcid == l.odcid,
        0 <= i < a.len(),
        came(h, cfg, l, a.take(i), a[i]),
        l.acts == a,
        a.is_prefix_of(m.acts),
        all_came(h, cfg, l),
    ensures
        came(h2, cfg, m, a.take(i), a[i]),
{
    let b = a.take(i);
    match a[i] {
        Act::Opened { at, .. } | Act::Refused { at, .. } => {
            assert(h2[at] == h[at]);
            if b.len() == 0 {
                lemma_ids_on(h, h2, cfg, l.tp, l.odcid, at);
            }
            lemma_tick_same(h, h2, at);
            if b.len() > 0 {
                lemma_birth_tick_same(h, h2, cfg, l);
                assert(b[0] == l.acts[0]);
            }
            let n = lemma_before_prefix(b);
            assert forall|k: int| 0 <= k < b.take(n).len() implies ((#[trigger] b.take(n)[k]) matches Act::Tls { rand, .. } ==> 0 <= rand < h.len()) by {
                reveal(all_came);
                assert(b.take(n)[k] == a[k]);
                assert(came(h, cfg, l, a.take(k), a[k]));
            }
            lemma_tls_same(h, h2, cfg, l, m, b.take(n));
        },
        Act::Tls { rand, .. } => {
            assert(h2[rand] == h[rand]);
            lemma_tick_same(h, h2, rand);
        },
        _ => {},
    }
}

/// What a step of the turn that drew `h[r]` may take: a datagram that comes in it (`h2[at]`, `at >= h.len()`), or the 1-RTT
/// packets of one that came before, which the handshake kept.
pub open spec fn taken_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, x: Act) -> bool {
    match x {
        Act::Opened { p, .. } | Act::Refused { p, .. } => at >= h.len() || p.kind is OneRtt && !hs_complete(h, cfg, l, before_tick(l.acts)),
        _ => true,
    }
}

/// The acts `xs` of a step in the turn that drew `h[r]`, of the datagram `h2[at]`, on a life there was.
#[verifier::spinoff_prover]
pub proof fn lemma_came_more(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, xs: Seq<Act>, at: int, r: int)
    requires
        all_came(h, cfg, l),
        ticks_ok(h, l),
        !over(l),
        h.is_prefix_of(h2),
        turn_at(h, r),
        forall|i: int| h.len() <= i < h2.len() ==> !(#[trigger] h2[i] is Clock),
        rx_acts(xs, at),
        forall|i: int| 0 <= i < xs.len() ==> ((#[trigger] xs[i]) is Tls || 0 <= at < h2.len() && h2[at] is Recv),
        forall|i: int| 0 <= i < xs.len() ==> taken_now(h, cfg, l, at, #[trigger] xs[i]),
        forall|i: int| 0 <= i < xs.len() ==> ((#[trigger] xs[i]) matches Act::Tls { rand, .. } ==> rand == r),
    ensures
        all_came(h2, cfg, more(l, xs)),
{
    let m = more(l, xs);
    let b = m.acts;
    lemma_last_tick(h, cfg, l, r);
    assert(l.acts =~= b.take(l.acts.len() as int));
    assert forall|i: int| l.acts.len() <= i < b.len() implies came(h2, cfg, m, b.take(i), #[trigger] b[i]) by {
        let x = xs[i - l.acts.len()];
        assert(b[i] == x);
        lemma_came_one(h, h2, cfg, l, m, xs, at, r, i);
    }
    lemma_came_on(h, h2, cfg, l, m);
}

#[verifier::spinoff_prover]
proof fn lemma_came_one(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, xs: Seq<Act>, at: int, r: int, i: int)
    requires
        all_came(h, cfg, l),
        l.acts.len() > 0,
        last_tick(l.acts) == Some(r - 1),
        m == more(l, xs),
        h.is_prefix_of(h2),
        turn_at(h, r),
        forall|i: int| h.len() <= i < h2.len() ==> !(#[trigger] h2[i] is Clock),
        rx_acts(xs, at),
        l.acts.len() <= i < m.acts.len(),
        ({
            let x = xs[i - l.acts.len()];
            &&& x is Tls || 0 <= at < h2.len() && h2[at] is Recv
            &&& taken_now(h, cfg, l, at, x)
            &&& x matches Act::Tls { rand, .. } ==> rand == r
        }),
    ensures
        came(h2, cfg, m, m.acts.take(i), m.acts[i]),
{
    let (b, x) = (m.acts.take(i), xs[i - l.acts.len()]);
    assert(m.acts[i] == x);
    assert(l.acts =~= b.take(l.acts.len() as int));
    assert forall|k: int| l.acts.len() <= k < b.len() implies !(#[trigger] b[k] is Tick) by {
        assert(b[k] == xs[k - l.acts.len()]);
    }
    lemma_no_ticks(l.acts, b);
    assert(is_rx(x));
    if x is Tls {
        lemma_turn_tick(h, h2, r);
    } else if at >= h.len() {
        lemma_came_new(h, h2, at, r);
    } else {
        lemma_came_held(h, h2, cfg, l, m, at, r);
    }
}

/// A datagram that comes after the turn's draw is the turn's.
#[verifier::spinoff_prover]
pub proof fn lemma_came_new(h: Seq<Ev>, h2: Seq<Ev>, at: int, r: int)
    requires
        h.is_prefix_of(h2),
        turn_at(h, r),
        h.len() <= at < h2.len(),
        forall|i: int| h.len() <= i < h2.len() ==> !(#[trigger] h2[i] is Clock),
    ensures
        tick_of(h2, at) == r - 1,
{
    assert(h2[r - 1] == h[r - 1]);
    assert forall|k: int| r - 1 < k <= at implies !(#[trigger] h2[k] is Clock) by {
        if k < h.len() {
            assert(h2[k] == h[k]);
        }
    }
    lemma_tick_at(h2, r - 1, at);
}

/// One that came before it came before the turn's clock read; and the handshake was as it was.
#[verifier::spinoff_prover]
proof fn lemma_came_held(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, r: int)
    requires
        all_came(h, cfg, l),
        m.tp == l.tp,
        h.is_prefix_of(h2),
        turn_at(h, r),
        0 <= at < h.len() && h2[at] is Recv,
    ensures
        at < r - 1,
        hs_complete(h2, cfg, m, before_tick(l.acts)) == hs_complete(h, cfg, l, before_tick(l.acts)),
{
    assert(h2[at] == h[at]);
    let n = lemma_before_prefix(l.acts);
    let c = l.acts.take(n);
    assert forall|k: int| 0 <= k < c.len() implies ((#[trigger] c[k]) matches Act::Tls { rand, .. } ==> 0 <= rand < h.len()) by {
        reveal(all_came);
        assert(c[k] == l.acts[k]);
        assert(came(h, cfg, l, l.acts.take(k), l.acts[k]));
    }
    lemma_tls_same(h, h2, cfg, l, m, c);
}

/// The acts of a life the datagram `h[at]` begins, with the draw `h[r]`.
#[verifier::spinoff_prover]
pub proof fn lemma_came_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, r: int)
    requires
        rx_acts(l.acts, at),
        l.acts.len() > 0 && begins(h, l, l.acts[0]) && first_ids(h, cfg, l, l.acts[0]),
        0 <= at < h.len() && h[at] is Recv,
        0 <= r < h.len() && h[r] is Rand && tick_of(h, r) > 0,
        forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tls { rand, .. } ==> rand == r),
    ensures
        all_came(h, cfg, l),
{
    reveal(all_came);
    assert forall|i: int| 0 <= i < l.acts.len() implies came(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        let a = l.acts.take(i);
        assert(is_rx(l.acts[i]));
        lemma_tick_last(a);
        assert forall|k: int| 0 <= k < a.len() implies !(#[trigger] a[k] is Tick) && (a[k] matches Act::Opened { at: b, .. } ==> b == at)
            && (a[k] matches Act::Refused { at: b, .. } ==> b == at) by {
            assert(a[k] == l.acts[k]);
        }
    }
}

/// The turn's draw, in the history the unit leaves.
pub proof fn lemma_turn_tick(h: Seq<Ev>, h2: Seq<Ev>, r: int)
    requires
        turn_at(h, r),
        h.is_prefix_of(h2),
    ensures
        h2[r] is Rand && tick_of(h2, r) > 0,
{
    assert(h2[r - 1] == h[r - 1] && h2[r] == h[r]);
    lemma_tick_at(h2, r - 1, r);
}

} // verus!

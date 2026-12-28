//! What `story::accounted_by` has of the lives without loss recovery's acts alone (`outs::lives_told`) holds of the whole ones: each packet
//! and call of TLS is as the RFC allows (`acts_heard`), came when it says (`all_came`), each draw sent is fresh (`all_fresh`), and the end of
//! the life is its last act, at its place in the turn (`ends_there`). `placed::fits` says where each act stands.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blind::lemma_blind_ends;
#[cfg(verus_keep_ghost)]
use crate::blind_rest::*;
use crate::came::*;
use crate::heard::*;
use crate::lives::ticks_ok;
use crate::master::*;
use crate::outs::all_fresh;
use crate::placed::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::plain_acts;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;

verus! {

/// The state goes once, last, after every datagram taken and in the turn the life is in (`gone_in`); and each `Tick` is a clock read.
#[verifier::opaque]
pub open spec fn ends_there(h: Seq<Ev>, l: Life) -> bool {
    &&& forall|i: int| 0 <= i < l.acts.len() - 1 ==> !((#[trigger] l.acts[i]) is Gone)
    &&& forall|i: int| 0 <= i < l.acts.len() ==> match #[trigger] l.acts[i] {
        Act::Tick { at } => 0 <= at < h.len() && h[at] is Clock,
        Act::Gone { at } => gone_in(h, l.acts.take(i), at),
        _ => true,
    }
}

proof fn lemma_strip_turn(a: Seq<Act>)
    ensures
        strip(before_tick(a)) == before_tick(strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_turn(a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

proof fn lemma_turns(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        strip(a) == strip(b),
        last_tick(a) == last_tick(b),
        this_turns(h, a, at),
    ensures
        this_turns(h, b, at),
{
    if last_tick(a) is None {
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: c, .. } ==> c == at) && (b[i] matches
            Act::Refused { at: c, .. } ==> c == at) by {
            if b[i] is Opened || b[i] is Refused {
                let n = lemma_act_in(b, a, i);
                assert(a[n] is Opened || a[n] is Refused);
            }
        }
    }
}

proof fn lemma_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain)
    requires
        alike(l, m, a, b),
        held_back(h, cfg, l, a, at, p),
    ensures
        held_back(h, cfg, m, b, at, p),
{
    lemma_folds(h, cfg, l, m, a, b);
    lemma_strip_turn(a);
    lemma_strip_turn(b);
    lemma_blind_tls(h, cfg, l, l, before_tick(a));
    lemma_blind_tls(h, cfg, m, l, before_tick(b));
}

#[verifier::spinoff_prover]
proof fn lemma_came(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, x: Act, y: Act)
    requires
        alike(l, m, a, b),
        blank(x) == blank(y),
        born(l) == born(m),
        came(h, cfg, l, a, x),
    ensures
        came(h, cfg, m, b, y),
{
    lemma_folds(h, cfg, l, m, a, b);
    match x {
        Act::Opened { at, p, .. } | Act::Refused { at, p, .. } => {
            if this_turns(h, a, at) {
                lemma_turns(h, a, b, at);
            } else {
                lemma_held(h, cfg, l, m, a, b, at, p);
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_whole_came(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        all_came(h, cfg, l),
    ensures
        all_came(h, cfg, m),
{
    reveal(all_came);
    lemma_blind_ends(h, l, m);
    assert forall|i: int| 0 <= i < m.acts.len() implies came(h, cfg, m, m.acts.take(i), #[trigger] m.acts[i]) by {
        if is_rec(m.acts[i]) {
            assert(i > 0) by {
                reveal(same_life);
            }
        } else {
            let n = lemma_at(l, m, i);
            assert(came(h, cfg, l, l.acts.take(n), l.acts[n]));
            lemma_came(h, cfg, l, m, l.acts.take(n), m.acts.take(i), l.acts[n], m.acts[i]);
        }
    }
}

/// `was_opened`, by what is left of the acts.
proof fn lemma_opened(a: Seq<Act>, b: Seq<Act>, k: PacketKind, pn: u64)
    requires
        strip(a) == strip(b),
        was_opened(a, k, pn),
    ensures
        was_opened(b, k, pn),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn);
    let n = lemma_act_in(a, b, i);
    assert(b[n] is Opened);
}

/// What lies between where a datagram was taken up and act `i`.
#[verifier::spinoff_prover]
proof fn lemma_between(l: Life, m: Life, n: int, i: int, s: nat, t: nat, at: int)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        0 <= n < l.acts.len(),
        0 <= i < m.acts.len(),
        s <= n && t <= i,
        alike(l, m, l.acts.take(n), m.acts.take(i)),
        alike(l, m, l.acts.take(s as int), m.acts.take(t as int)),
        forall|k: int| s <= k < l.acts.take(n).len() ==> !((#[trigger] l.acts.take(n)[k]) is Tick) && (l.acts.take(n)[k] matches Act::Opened {
            at: b,
            ..
        } ==> b == at),
    ensures
        forall|k: int| t <= k < m.acts.take(i).len() ==> !((#[trigger] m.acts.take(i)[k]) is Tick) && (m.acts.take(i)[k] matches Act::Opened {
            at: b,
            ..
        } ==> b == at),
{
    let (a, b) = (l.acts.take(n), m.acts.take(i));
    assert forall|k: int| t <= k < b.len() implies !((#[trigger] b[k]) is Tick) && (b[k] matches Act::Opened { at: c, .. } ==> c == at) by {
        if !is_rec(m.acts[k]) {
            let q = lemma_fit_place(l, m, k);
            lemma_strip_take(m.acts, t as int, k);
            lemma_strip_take(m.acts, k, i);
            assert(plain_acts(l.acts)) by {
                reveal(fits);
            }
            lemma_strip_plain(l.acts, n);
            lemma_strip_plain(l.acts, s as int);
            assert(q >= s && q < n);
            assert(a[q] == l.acts[q]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unprotected(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, off: nat, k: PacketKind, g: nat, lg: Option<u64>)
    requires
        alike(l, m, a, b),
    ensures
        keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, m, b, k, g),
        unprotected(h, cfg, l, a, d, off, k, g, lg) == unprotected(h, cfg, m, b, d, off, k, g, lg),
{
    lemma_folds(h, cfg, l, m, a, b);
    assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, m, b, k, g));
    assert(Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(
        3,
        |i: int| if i == space_idx(k) { keys_of(h, cfg, m, b, k, g) } else { None },
    ));
}

/// What was opened by the time the datagram's packets were looked at, in both.
#[verifier::spinoff_prover]
proof fn lemma_seen_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        same_life(l, m),
        alike(l, m, a, b),
    ensures
        largest_opened(a, k) == largest_opened(b, k),
        discarded(h, cfg, m, b, k) ==> discarded(h, cfg, l, a, k),
{
    if discarded(h, cfg, m, b, k) {
        lemma_turn(l, m, a, b);
        lemma_discarded(h, cfg, m, l, b, a, k);
    }
    lemma_strip_gens(a, k);
    lemma_strip_gens(b, k);
}

#[verifier::spinoff_prover]
proof fn lemma_heard_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, n: int, i: int, at: int, off: nat, gen: nat, s: nat, t: nat, p: SpecPlain)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        0 <= n < l.acts.len(),
        0 <= i < m.acts.len(),
        alike(l, m, l.acts.take(n), m.acts.take(i)),
        seen_as(l, m, n, i, s, t),
        taken_heard(h, cfg, l, l.acts.take(n), at, off, gen, s, p),
    ensures
        taken_heard(h, cfg, m, m.acts.take(i), at, off, gen, t, p),
        largest_opened(l.acts.take(n).take(s as int), p.kind) == largest_opened(m.acts.take(i).take(t as int), p.kind),
{
    hide(discarded);
    let (a, b) = (l.acts.take(n), m.acts.take(i));
    assert(s <= n);
    reveal(seen_as);
    assert(a.take(s as int) =~= l.acts.take(s as int) && b.take(t as int) =~= m.acts.take(t as int));
    lemma_between(l, m, n, i, s, t, at);
    lemma_folds(h, cfg, l, m, a, b);
    lemma_seen_same(h, cfg, l, m, a.take(s as int), b.take(t as int), p.kind);
    if was_opened(b, p.kind, p.pn) {
        lemma_opened(b, a, p.kind, p.pn);
    }
    lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, p.kind, gen, None);
}

#[verifier::spinoff_prover]
proof fn lemma_tls_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        same_life(l, m),
        crypto_given(h, cfg, m),
        0 <= i < m.acts.len(),
        m.acts[i] is Tls,
    ensures
        crate::fed::tls_heard(h, cfg, m, m.acts.take(i), m.acts[i]->Tls_level, m.acts[i]->Tls_data, m.acts[i]->Tls_rand),
{
    assert(gives_tls(h, cfg, m, m.acts.take(i), m.acts[i]));
}

/// A packet opened or refused, in the whole life.
#[verifier::spinoff_prover]
proof fn lemma_packet_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        acts_heard(h, cfg, l),
        0 <= i < m.acts.len(),
        m.acts[i] is Opened || m.acts[i] is Refused,
    ensures
        match m.acts[i] {
            Act::Opened { at, off, gen, seen, p } => opened_heard(h, cfg, m, m.acts.take(i), at, off, gen, seen, p),
            Act::Refused { at, off, gen, seen, p, code } => refused_heard(h, cfg, m, m.acts.take(i), at, off, gen, seen, p, code),
            _ => true,
        },
{
    let n = lemma_fit_place(l, m, i);
    let (a, b) = (l.acts.take(n), m.acts.take(i));
    match l.acts[n] {
        Act::Opened { at, off, gen, seen, p } => {
            assert(opened_heard(h, cfg, l, a, at, off, gen, seen, p)) by {
                reveal(acts_heard);
            }
            let t = seen_of(m.acts[i]);
            lemma_heard_same(h, cfg, l, m, n, i, at, off, gen, seen, t, p);
            lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind));
        },
        Act::Refused { at, off, gen, seen, p, code } => {
            assert(refused_heard(h, cfg, l, a, at, off, gen, seen, p, code)) by {
                reveal(acts_heard);
            }
            let t = seen_of(m.acts[i]);
            lemma_heard_same(h, cfg, l, m, n, i, at, off, gen, seen, t, p);
            lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind));
        },
        _ => {},
    }
}

/// The keys of a packet refused were there in the whole life, too.
#[verifier::spinoff_prover]
proof fn lemma_keys_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        same_life(l, m),
        acts_heard(h, cfg, l),
        0 <= i < m.acts.len(),
        m.acts[i] is Refused,
    ensures
        !keys_gone(h, cfg, m, m.acts.take(i), m.acts[i]->Refused_p.kind),
{
    let n = lemma_at(l, m, i);
    let k = m.acts[i]->Refused_p.kind;
    assert(l.acts[n] is Refused && l.acts[n]->Refused_p.kind == k);
    assert(!keys_gone(h, cfg, l, l.acts.take(n), k)) by {
        reveal(acts_heard);
    }
    reveal(keys_gone);
    if discarded(h, cfg, m, m.acts.take(i), k) {
        crate::live_rx::lemma_blind_gone(h, cfg, l, m, l.acts.take(n), m.acts.take(i), k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_whole_acts_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        acts_heard(h, cfg, l),
        crypto_given(h, cfg, m),
    ensures
        acts_heard(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies match #[trigger] m.acts[i] {
        Act::Opened { at, off, gen, seen, p } => opened_heard(h, cfg, m, m.acts.take(i), at, off, gen, seen, p),
        Act::Refused { at, off, gen, seen, p, code } => refused_heard(h, cfg, m, m.acts.take(i), at, off, gen, seen, p, code) && !keys_gone(
            h, cfg, m, m.acts.take(i), p.kind),
        Act::Tls { level, data, rand } => crate::fed::tls_heard(h, cfg, m, m.acts.take(i), level, data, rand),
        _ => true,
    } by {
        if m.acts[i] is Opened || m.acts[i] is Refused {
            lemma_packet_same(h, cfg, l, m, i);
            if m.acts[i] is Refused {
                lemma_keys_same(h, cfg, l, m, i);
            }
        } else if m.acts[i] is Tls {
            lemma_tls_same(h, cfg, l, m, i);
        }
    }
    reveal(acts_heard);
}

#[verifier::spinoff_prover]
proof fn lemma_whole_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        all_fresh(h, cfg, l),
    ensures
        all_fresh(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> forall|k: int|
        0 <= k < ps.len() ==> fresh_ok(h, cfg, m, at, #[trigger] ps[k])) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            assert forall|k: int| 0 <= k < ps.len() implies fresh_ok(h, cfg, m, at, #[trigger] ps[k]) by {
                assert(fresh_ok(h, cfg, l, at, ps[k]));
                assert(l.chals == m.chals);
            }
        }
    }
}

proof fn lemma_last_read(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        last_tick(a) == last_tick(b),
        a.len() > 0,
    ensures
        last_read(a) == last_read(b),
{
    lemma_strip_len(a);
    lemma_strip_len(b);
    assert(blank(a[0]) == blank(b[0]));
}

#[verifier::spinoff_prover]
proof fn lemma_whole_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int, at: int)
    requires
        same_life(l, m),
        ticks_ok(h, l),
        0 <= i < m.acts.len(),
        m.acts[i] == (Act::Gone { at }),
    ensures
        gone_in(h, m.acts.take(i), at),
        forall|k: int| i < k < m.acts.len() ==> !((#[trigger] m.acts[k]) is Gone),
{
    let n = lemma_at(l, m, i);
    assert(l.acts[n] == m.acts[i]);
    assert(n == l.acts.len() - 1);
    let (a, b) = (l.acts.take(n), m.acts.take(i));
    assert(a =~= l.acts.drop_last());
    assert(gone_in(h, a, at));
    assert(a.len() > 0) by {
        assert(!(l.acts[0] is Gone));
    }
    lemma_folds(h, cfg, l, m, a, b);
    lemma_last_read(a, b);
    assert forall|k: int, c: int| 0 <= k < b.len() && #[trigger] takes(b[k], c) implies c < at by {
        let q = lemma_act_in(b, a, k);
        assert(takes(a[q], c));
    }
    assert forall|k: int| i < k < m.acts.len() implies !((#[trigger] m.acts[k]) is Gone) by {
        if m.acts[k] is Gone {
            let q = lemma_at(l, m, k);
            assert(q == l.acts.len() - 1);
            lemma_strip_take(m.acts, i, k);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_whole_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        ticks_ok(h, l),
    ensures
        ends_there(h, m),
{
    reveal(ends_there);
    assert(l.acts.last() is Gone ==> m.acts.last() is Gone) by {
        reveal(same_life);
    }
    assert forall|i: int| 0 <= i < m.acts.len() - 1 implies !((#[trigger] m.acts[i]) is Gone) by {
        if m.acts[i] is Gone {
            lemma_whole_gone(h, cfg, l, m, i, m.acts[i]->Gone_at);
            let n = lemma_at(l, m, i);
            assert(l.acts[n] is Gone);
            assert(m.acts[m.acts.len() - 1] is Gone);
        }
    }
    assert forall|i: int| 0 <= i < m.acts.len() implies match #[trigger] m.acts[i] {
        Act::Tick { at } => 0 <= at < h.len() && h[at] is Clock,
        Act::Gone { at } => gone_in(h, m.acts.take(i), at),
        _ => true,
    } by {
        if let Act::Tick { at } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
        } else if let Act::Gone { at } = m.acts[i] {
            lemma_whole_gone(h, cfg, l, m, i, at);
        }
    }
}

/// All four, of one life.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        fits(l.acts, m.acts),
        ticks_ok(h, l) && all_came(h, cfg, l) && acts_heard(h, cfg, l) && all_fresh(h, cfg, l),
        crypto_given(h, cfg, m),
    ensures
        ends_there(h, m) && all_came(h, cfg, m) && acts_heard(h, cfg, m) && all_fresh(h, cfg, m),
{
    lemma_whole_came(h, cfg, l, m);
    lemma_whole_acts_heard(h, cfg, l, m);
    lemma_whole_fresh(h, cfg, l, m);
    lemma_whole_ends(h, cfg, l, m);
}

} // verus!

//! `master::closes_timely` reads nothing of loss recovery's acts: what a life took in stands in the same order in the whole life, and what must
//! end the one must end the other.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
use quic::frame::SpecFrame;
use quic::api_spec::p4d::conf_limit;
use quic::codes::PN_MAX;
use quic::payload::PacketKind;
use vstd::arithmetic::power2::pow2;

verus! {

/// What must close the one must close the other.
proof fn lemma_must_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        must_close(h, cfg, l, a),
    ensures
        must_close(h, cfg, m, b),
{
    hide(rfc_h3_close);
    if must_end(h, cfg, l, a) {
        lemma_must(h, cfg, l, m, a, b);
    } else {
        lemma_folds(h, cfg, l, m, a, b);
        lemma_seen(h, cfg, l, m, a, b);
        let c = choose|c: u64| #[trigger] app_ends(h, cfg, l, a, c);
        assert(!critical_ends(h, a));
        let id = choose|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c) && (id % 4 == 0
            ==> request_ends(h, l, a, id));
        assert(h3_read(a, id) == h3_read(b, id));
        if id % 4 == 0 {
            crate::blind_reads::lemma_heeded_same(h, l, m, a, b, id);
        }
        assert(rfc_h3_close(h3_seen(h, m, b), id, h3_read(b, id).1, c));
        assert(app_ends(h, cfg, m, b, c));
    }
}

/// Act `i` of `b`, one behind the first `k`, in `a`: it is behind the first `n`.
proof fn lemma_behind(a: Seq<Act>, b: Seq<Act>, n: int, k: int, i: int) -> (p: int)
    requires
        strip(a) == strip(b),
        0 <= n <= a.len(),
        0 <= k <= i < b.len(),
        strip(b.take(k)) == strip(a.take(n)),
        !is_rec(b[i]),
    ensures
        n <= p < a.len(),
        blank(a[p]) == blank(b[i]),
        strip(a.take(p)) == strip(b.take(i)),
{
    let p = lemma_place(a, b, i);
    lemma_strip_take(b, k, i);
    if p < n {
        lemma_strip_take(a, p, n);
    }
    p
}

#[verifier::spinoff_prover]
proof fn lemma_once_same(a: Seq<Act>, b: Seq<Act>, n: int, k: int)
    requires
        strip(a) == strip(b),
        0 <= n <= a.len(),
        0 <= k <= b.len(),
        strip(b.take(k)) == strip(a.take(n)),
        at_once(a, n),
    ensures
        at_once(b, k),
{
    assert forall|i: int, j: int| #![trigger b[i], b[j]] k <= i < b.len() && k <= j < b.len() && dgram_of(b[i]) is Some && dgram_of(b[j]) is Some implies dgram_of(
        b[i]) == dgram_of(b[j]) by {
        let (p, q) = (lemma_behind(a, b, n, k, i), lemma_behind(a, b, n, k, j));
        assert(dgram_of(a[p]) == dgram_of(b[i]) && dgram_of(a[q]) == dgram_of(b[j]));
    }
    assert forall|i: int, j: int| #![trigger b[i], b[j]] k <= i < j < b.len() && b[i] is Tick implies !takes_in(b[j]) by {
        if takes_in(b[j]) {
            let (p, q) = (lemma_behind(a, b, n, k, i), lemma_behind(a, b, n, k, j));
            lemma_strip_take(b, i, j);
            if q <= p {
                lemma_strip_take(a, q, p);
            }
            assert(a[p] is Tick && takes_in(a[q]));
        }
    }
}

proof fn lemma_timely_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        closed_promptly(h, cfg, l, a),
    ensures
        closed_promptly(h, cfg, m, b),
{
    hide(must_close);
    let n = choose|n: int| 0 <= n <= a.len() && !must_close(h, cfg, l, #[trigger] a.take(n)) && at_once(a, n);
    let k = lemma_cut(a, b, n);
    lemma_once_same(a, b, n, k);
    let (x, y) = (a.take(n), b.take(k));
    if must_close(h, cfg, m, y) {
        assert(starts(x) && starts(y));
        lemma_turn(l, m, x, y);
        lemma_must_shut(h, cfg, m, l, y, x);
    }
}

pub proof fn lemma_strip_shut(h: Seq<Ev>, a: Seq<Act>)
    ensures
        closed_by_us(h, a) == closed_by_us(h, strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_shut(h, a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

proof fn lemma_them_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        closed_by_them(h, a),
    ensures
        closed_by_them(h, b),
{
    lemma_folds(h, cfg, l, m, a, b);
    if was_reset(a) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Reset;
        let n = lemma_act_in(a, b, i);
        assert(b[n] is Reset);
    }
}

/// Nothing more may be sent beside the one acts if beside the other: a space's keys sealed all they may.
#[verifier::spinoff_prover]
proof fn lemma_keys_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(l, m, a, b),
        !discarded(h, cfg, l, a, k),
        sealed(a, k, 0) >= conf_limit(),
    ensures
        !discarded(h, cfg, m, b, k),
        sealed(b, k, 0) >= conf_limit(),
{
    hide(discarded);
    hide(sealed);
    lemma_turn(l, m, a, b);
    if discarded(h, cfg, m, b, k) {
        lemma_discarded(h, cfg, m, l, b, a, k);
    }
    lemma_blind_sealing(h, a, k, 0);
    lemma_blind_sealing(h, b, k, 0);
}

/// Or no packet number size is left.
#[verifier::spinoff_prover]
proof fn lemma_size_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(l, m, a, b),
        !discarded(h, cfg, l, a, k),
        sent_since_ack(h, a, k) + 1 >= pow2(31),
    ensures
        !discarded(h, cfg, m, b, k),
        sent_since_ack(h, b, k) + 1 >= pow2(31),
{
    hide(discarded);
    hide(pkts);
    hide(top_named);
    lemma_turn(l, m, a, b);
    if discarded(h, cfg, m, b, k) {
        lemma_discarded(h, cfg, m, l, b, a, k);
    }
    lemma_folds(h, cfg, l, m, a, b);
    lemma_blind_sealing(h, a, k, 0);
    lemma_blind_sealing(h, b, k, 0);
}

#[verifier::spinoff_prover]
proof fn lemma_spent_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        spent(h, cfg, l, a),
    ensures
        spent(h, cfg, m, b),
{
    hide(discarded);
    hide(sealed);
    hide(pkts);
    hide(sent_since_ack);
    hide(count_of);
    if !discarded(h, cfg, l, a, PacketKind::Initial) && sealed(a, PacketKind::Initial, 0) >= conf_limit() {
        lemma_keys_spent(h, cfg, l, m, a, b, PacketKind::Initial);
    } else if !discarded(h, cfg, l, a, PacketKind::Handshake) && sealed(a, PacketKind::Handshake, 0) >= conf_limit() {
        lemma_keys_spent(h, cfg, l, m, a, b, PacketKind::Handshake);
    } else if count_of(pkts(h, a), PacketKind::OneRtt) >= PN_MAX {
        lemma_blind_sealing(h, a, PacketKind::OneRtt, 0);
        lemma_blind_sealing(h, b, PacketKind::OneRtt, 0);
    } else {
        let k = choose|k: PacketKind| !#[trigger] discarded(h, cfg, l, a, k) && sent_since_ack(h, a, k) + 1 >= pow2(31);
        lemma_size_spent(h, cfg, l, m, a, b, k);
    }
}

proof fn lemma_shut_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        closed_by_us(h, a) is Some,
    ensures
        closed_by_us(h, b) is Some,
{
    lemma_strip_shut(h, a);
    lemma_strip_shut(h, b);
}

/// What `ending` says of the one it says of the other.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_ending(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        ending(h, cfg, l, a),
    ensures
        ending(h, cfg, m, b),
{
    hide(must_close);
    if closed_by_us(h, a) is Some {
        lemma_shut_same(h, cfg, l, m, a, b);
    } else if closed_by_them(h, a) {
        lemma_them_same(h, cfg, l, m, a, b);
    } else if must_close(h, cfg, l, a) {
        lemma_must_shut(h, cfg, l, m, a, b);
    } else {
        lemma_spent_same(h, cfg, l, m, a, b);
    }
}

/// Both have a violation not yet answered, or neither.
proof fn lemma_open_wrong(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        must_close(h, cfg, m, b) && !closed_by_them(h, b),
    ensures
        must_close(h, cfg, l, a) && !closed_by_them(h, a),
        closed_by_us(h, a) == closed_by_us(h, b),
{
    lemma_turn(l, m, a, b);
    lemma_must_shut(h, cfg, m, l, b, a);
    if closed_by_them(h, a) {
        lemma_them_same(h, cfg, l, m, a, b);
    }
    lemma_strip_shut(h, a);
    lemma_strip_shut(h, b);
}

/// `not_milder`, by name.
#[verifier::opaque]
pub open spec fn milder_not(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: bool, y: u64) -> bool {
    not_milder(h, cfg, l, a, x, y)
}

proof fn lemma_milder_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        milder_not(h, cfg, l, a, app, c),
    ensures
        milder_not(h, cfg, m, b, app, c),
{
    reveal(milder_not);
    if must_close(h, cfg, m, b) && !closed_by_them(h, b) {
        lemma_open_wrong(h, cfg, l, m, a, b);
        if broken(h, cfg, l, a, app, c) {
            lemma_broken(h, cfg, l, m, a, b, app, c);
        } else if closed_promptly(h, cfg, l, a) {
            lemma_timely_same(h, cfg, l, m, a, b);
        }
    }
}

/// The arms of `close_timely`.
proof fn lemma_arms(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> (y: u64)
    requires
        close_timely(h, cfg, l, a, k, app, c),
    ensures
        milder_not(h, cfg, l, a, app, c) || !app && !(k is OneRtt) && c == quic::codes::APPLICATION_ERROR && app_known(h, cfg, l, a, y) && milder_not(
            h, cfg, l, a, true, y),
{
    hide(not_milder);
    reveal(milder_not);
    choose|y: u64| #[trigger] app_known(h, cfg, l, a, y) && not_milder(h, cfg, l, a, true, y)
}

proof fn lemma_arm_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64, y: u64)
    requires
        milder_not(h, cfg, l, a, app, c) || !app && !(k is OneRtt) && c == quic::codes::APPLICATION_ERROR && app_known(h, cfg, l, a, y) && milder_not(
            h, cfg, l, a, true, y),
    ensures
        close_timely(h, cfg, l, a, k, app, c),
{
    hide(not_milder);
    reveal(milder_not);
}

proof fn lemma_close_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        close_timely(h, cfg, l, a, k, app, c),
    ensures
        close_timely(h, cfg, m, b, k, app, c),
{
    hide(close_timely);
    let y = lemma_arms(h, cfg, l, a, k, app, c);
    if milder_not(h, cfg, l, a, app, c) {
        lemma_milder_same(h, cfg, l, m, a, b, app, c);
    } else {
        lemma_app_known(h, cfg, l, m, a, b, y);
        lemma_milder_same(h, cfg, l, m, a, b, true, y);
    }
    lemma_arm_of(h, cfg, m, b, k, app, c, y);
}

pub proof fn lemma_rest_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        closes_timely(h, cfg, l),
    ensures
        closes_timely(h, cfg, m),
{
    hide(close_timely);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_timely(
        h, cfg, m, m.acts.take(i), ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_timely(h, cfg, l, a, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies (#[trigger] ps[j].frames[x] matches
                SpecFrame::ConnectionClose { app, error_code, .. } ==> close_timely(h, cfg, m, b, ps[j].kind, app, error_code)) by {
                if let SpecFrame::ConnectionClose { app, error_code, .. } = ps[j].frames[x] {
                    lemma_close_same(h, cfg, l, m, a, b, ps[j].kind, app, error_code);
                }
            }
        }
    }
}

} // verus!

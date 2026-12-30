//! blind_rest.rs for one more conjunct of `master::accounts_proved`: why the state of a connection was dropped (`gone_known`).
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::master::*;
use crate::slept::lemma_blind_idle;
use crate::strip::*;
use crate::theorem::*;
use quic::payload::PacketKind;

verus! {

pub proof fn lemma_blind_closed(h: Seq<Ev>, a: Seq<Act>)
    ensures
        closed_by_us(h, strip(a)) == closed_by_us(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_blind_closed(h, a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
            assert(strip(a).last() == blank(a.last()));
        }
    }
}

/// From the place that `b` has for the first `n` acts of `a` on, `b` does no more of an open connection than `a` does from there.
pub proof fn lemma_blind_works(a: Seq<Act>, b: Seq<Act>, n: int, k: int)
    requires
        strip(a) == strip(b),
        0 <= n <= a.len(),
        0 <= k <= b.len(),
        strip(a.take(n)) == strip(b.take(k)),
        works_on(b, k),
    ensures
        works_on(a, n),
{
    let i = choose|i: int| k <= i < b.len() && #[trigger] live_act(b[i]);
    let v = lemma_place(a, b, i);
    assert(live_act(a[v]));
    if v < n {
        lemma_strip_take(a, v, n);
        lemma_strip_take(b, k, i);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        times_up(h, cfg, l, a),
    ensures
        times_up(h, cfg, m, b),
{
    lemma_folds(h, cfg, l, m, a, b);
    lemma_blind_idle(h, a);
    lemma_blind_idle(h, b);
    if a.len() > 0 {
        crate::slept::lemma_first_time(h, a, b);
    } else {
        assert(a.take(1) =~= b.take(1));
    }
}

proof fn lemma_timed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        alike(l, m, a, b),
        timed_out_at(h, cfg, l, a, n),
    ensures
        exists|k: int| #[trigger] timed_out_at(h, cfg, m, b, k),
{
    let k = lemma_cut(a, b, n);
    if works_on(b, k) {
        lemma_blind_works(a, b, n, k);
    }
    lemma_starts_take(a, n);
    lemma_starts_take(b, k);
    lemma_up(h, cfg, l, m, a.take(n), b.take(k));
    assert(timed_out_at(h, cfg, m, b, k));
}

pub proof fn lemma_starts_take(a: Seq<Act>, n: int)
    requires
        starts(a),
        0 <= n <= a.len(),
    ensures
        starts(a.take(n)),
{
}

pub proof fn lemma_unproved_blind(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        unproved(a),
    ensures
        unproved(b),
{
    assert forall|i: int, j: int| #![trigger b[i], b[j]] 0 <= i < j < b.len() && b[j] is Opened implies !(b[i] is Opened && b[i]->Opened_p.kind is Handshake) by {
        if b[i] is Opened {
            let n = lemma_place(a, b, i);
            let m = lemma_place(a, b, j);
            lemma_place_order(a, b, i, j, n, m);
            assert(a[n] is Opened && a[m] is Opened);
        }
    }
}

pub proof fn lemma_moved(h: Seq<Ev>, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        moved_about(h, l),
    ensures
        moved_about(h, m),
{
    let (i, n) = choose|i: int, n: int| #![trigger h[i], h[n]]
        0 <= i < h.len() && 0 <= n < h.len() && h[i] is Recv && h[n] is Recv && came_for(h, l, i) && came_for(h, l, n) && ev_peer(h[i])
            != ev_peer(h[n]);
    lemma_blind_came_same(h, l, m, i);
    lemma_blind_came_same(h, l, m, n);
    assert(h[i] is Recv && h[n] is Recv);
}

/// The same of the frame that gave nothing new.
pub proof fn lemma_again_blind(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        told_retire_again(a),
    ensures
        told_retire_again(b),
{
    let (n, j) = choose|n: int, j: int| #[trigger] repeats_at(a, n, j) && forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened);
    let k = lemma_place(b, a, n);
    assert(blank(b[k]) == blank(a[n]));
    assert(b[k]->Opened_p == a[n]->Opened_p);
    assert(first_scid(a) == first_scid(b)) by {
        let z = lemma_place(b, a, 0);
        if z > 0 {
            let y = lemma_place(a, b, 0);
            lemma_place_order(a, b, 0, z, y, 0);
        }
        assert(blank(b[0]) == blank(a[0]));
    }
    let r = a[n]->Opened_p.frames[j]->NewConnectionId_retire_prior_to;
    assert forall|m: int, i: int| 0 <= m && (m < k || m == k && i < j) implies !#[trigger] asked_below(b, m, i, r) by {
        if asked_below(b, m, i, r) {
            if m < k {
                let y = lemma_place(a, b, m);
                assert(blank(a[y]) == blank(b[m]));
                lemma_place_order(a, b, m, k, y, n);
                assert(asked_below(a, y, i, r));
            } else {
                assert(asked_below(a, n, i, r));
            }
        }
    }
    assert(repeats_at(b, k, j)) by {
        let f = a[n]->Opened_p.frames[j];
        let (seq, cid) = (f->NewConnectionId_seq, f->NewConnectionId_cid);
        if !(seq == 0 || cid == first_scid(a)) {
            let (m, i) = choose|m: int, i: int| #[trigger] given_at(a, m, i, seq, cid) && 0 <= m && (m < n || m == n && i < j);
            if m < n {
                let y = lemma_place(b, a, m);
                assert(blank(b[y]) == blank(a[m]));
                lemma_place_order(b, a, m, n, y, k);
                assert(given_at(b, y, i, seq, cid));
            } else {
                assert(given_at(b, k, i, seq, cid));
            }
        }
    }
    assert forall|m: int| k < m < b.len() implies !((#[trigger] b[m]) is Opened) by {
        if b[m] is Opened {
            let x = lemma_place(a, b, m);
            lemma_place_order(a, b, k, m, n, x);
            assert(a[x] is Opened);
        }
    }
}

pub proof fn lemma_retire_blind(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        told_retire(a),
    ensures
        told_retire(b),
{
    let n = choose|n: int| #[trigger] retires_at(a, n) && forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened);
    let k = lemma_place(b, a, n);
    assert(blank(b[k]) == blank(a[n]));
    assert(b[k]->Opened_p == a[n]->Opened_p);
    assert(retires_at(b, k));
    assert forall|m: int| k < m < b.len() implies !((#[trigger] b[m]) is Opened) by {
        if b[m] is Opened {
            let j = lemma_place(a, b, m);
            lemma_place_order(a, b, k, m, n, j);
            assert(a[j] is Opened);
        }
    }
}

proof fn lemma_asks_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, d: Seq<u8>, x: Addr) -> (k: int)
    requires
        strip(a) == strip(b),
        asks_at(h, a, i, d, x),
    ensures
        asks_at(h, b, k, d, x),
        0 <= k < b.len(),
        blank(b[k]) == blank(a[i]),
{
    let k = lemma_place(b, a, i);
    assert(blank(b[k]) == blank(a[i]));
    k
}

pub proof fn lemma_asked_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        asked_path(h, a),
    ensures
        asked_path(h, b),
{
    let (i, d, x) = choose|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_open(h, a, i, d, x) && newest_ask(h, a, i, x);
    let k = lemma_place(b, a, i);
    assert(blank(b[k]) == blank(a[i]));
    assert(asks_at(h, b, k, d, x));
    assert forall|j: int, e: Seq<u8>| k < j implies !#[trigger] asks_at(h, b, j, e, x) by {
        if asks_at(h, b, j, e, x) {
            let m = lemma_place(a, b, j);
            lemma_place_order(a, b, k, j, i, m);
            assert(blank(a[m]) == blank(b[j]));
            assert(asks_at(h, a, m, e, x));
        }
    }
    assert(newest_ask(h, b, k, x));
    if answered_since(b, k, d) {
        let n = choose|n: int| k < n < b.len() && answered_by(#[trigger] b[n], d);
        let m = lemma_place(a, b, n);
        lemma_place_order(a, b, k, n, i, m);
        assert(answered_by(a[m], d));
        assert(answered_since(a, i, d));
        let (e, y) = choose|e: int, y: Addr| y != x && #[trigger] asks_at(h, a, e, d, y);
        let g = lemma_asks_blind(h, a, b, e, d, y);
        assert(asks_else(h, b, d, x));
    }
    assert(asks_open(h, b, k, d, x));
}

/// What the acts say of the end is blind to loss recovery's acts.
pub proof fn lemma_rest_told(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        starts(a) && starts(b),
        strip(a) == strip(b),
        end_told(h, a, at),
    ensures
        end_told(h, b, at),
        crate::gone_told::end_kept(h, a, at) ==> crate::gone_told::end_kept(h, b, at),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_closed(h, a);
    lemma_blind_closed(h, b);
    crate::gone_told::lemma_token_blind(h, a, b, at);
    reveal(end_told);
    if told_retire(a) {
        lemma_retire_blind(a, b);
    }
    if asked_path(h, a) {
        lemma_asked_blind(h, a, b);
    }
}

proof fn lemma_rest_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        end_shown(h, cfg, l, a, n),
    ensures
        exists|k: int| #[trigger] end_shown(h, cfg, m, b, k),
{
    let k = lemma_cut(a, b, n);
    if works_on(b, k) {
        lemma_blind_works(a, b, n, k);
    }
    lemma_starts_take(a, n);
    lemma_starts_take(b, k);
    if times_up(h, cfg, l, a.take(n)) {
        lemma_up(h, cfg, l, m, a.take(n), b.take(k));
    } else {
        let (s, app, c) = choose|s: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, a.take(n), s, app, c);
        lemma_known(h, cfg, l, m, a.take(n), b.take(k), s, app, c);
    }
    assert(end_shown(h, cfg, m, b, k));
}

pub proof fn lemma_rest_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        failed_shut(h, cfg, l, a),
    ensures
        failed_shut(h, cfg, m, b),
{
    reveal(failed_shut);
    let n = choose|n: int| #[trigger] end_shown(h, cfg, l, a, n);
    lemma_rest_shown(h, cfg, l, m, a, b, n);
    lemma_blind(h, a);
    lemma_blind(h, b);
}

/// Why a connection was over, of two lives that are one.
pub proof fn lemma_rest_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        end_known(h, cfg, l, a, at),
    ensures
        end_known(h, cfg, m, b, at),
{
    reveal(end_known);
    if end_told(h, a, at) {
        lemma_rest_told(h, a, b, at);
    } else {
        let n = choose|n: int| #[trigger] end_shown(h, cfg, l, a, n);
        lemma_rest_shown(h, cfg, l, m, a, b, n);
    }
}

/// The grounds but the time.
pub proof fn lemma_rest_else(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        gone_else(h, a, at),
    ensures
        gone_else(h, b, at),
{
    reveal(gone_else);
    if end_told(h, a, at) {
        lemma_rest_told(h, a, b, at);
    }
    if unproved(a) {
        lemma_unproved_blind(a, b);
    }
}

/// The acts before the last, of two lives that are one.
pub proof fn lemma_rest_last(l: Life, m: Life)
    requires
        same_life(l, m),
        m.acts.len() > 0 && m.acts.last() is Gone,
    ensures
        l.acts.len() > 0 && l.acts.last() == m.acts.last(),
        alike(l, m, l.acts.drop_last(), m.acts.drop_last()),
{
    let (a, b) = (l.acts.drop_last(), m.acts.drop_last());
    reveal(same_life);
    assert(strip(l.acts).last() == blank(l.acts.last()) && strip(m.acts).last() == blank(m.acts.last()));
    assert(strip(l.acts).drop_last() =~= strip(a) && strip(m.acts).drop_last() =~= strip(b));
}

#[verifier::spinoff_prover]
pub proof fn lemma_rest_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        gone_known(h, cfg, l),
    ensures
        gone_known(h, cfg, m),
{
    hide(timed_out_at);
    hide(moved_about);
    if m.acts.len() > 0 && m.acts.last() is Gone {
        let (a, b) = (l.acts.drop_last(), m.acts.drop_last());
        let at = m.acts.last()->Gone_at;
        lemma_rest_last(l, m);
        assert(gone_for(h, cfg, l, a, at));
        reveal(gone_for);
        if exists|n: int| #[trigger] timed_out_at(h, cfg, l, a, n) {
            let n = choose|n: int| #[trigger] timed_out_at(h, cfg, l, a, n);
            lemma_timed(h, cfg, l, m, a, b, n);
        } else if gone_else(h, a, at) {
            lemma_rest_else(h, a, b, at);
        } else if failed_shut(h, cfg, l, a) {
            lemma_rest_failed(h, cfg, l, m, a, b);
        } else {
            lemma_moved(h, l, m);
        }
    }
}

} // verus!

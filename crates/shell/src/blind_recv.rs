//! `blind.rs` for the clauses of what is received (`master::answered_ok`, `master::begun_ok`): they read nothing of loss recovery's acts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::initial_of;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_dcid;

verus! {

/// Two lists of lives that differ in loss recovery's acts alone, with clock reads that rise.
#[verifier::opaque]
pub open spec fn twins(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    &&& ls.len() == ms.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> same_life(#[trigger] ls[j], ms[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j])
}

proof fn lemma_twins(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
    ensures
        twins(h, ls, ms),
        twins(h, ms, ls),
        same_lives(ms, ls),
{
    reveal(twins);
    reveal(same_lives);
    assert forall|j: int| 0 <= j < ms.len() implies same_life(#[trigger] ms[j], ls[j]) by {
        lemma_flip(ls[j], ms[j]);
    }
}

/// One pair of them.
proof fn lemma_twin(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        twins(h, ls, ms),
        0 <= j < ls.len(),
    ensures
        ls.len() == ms.len(),
        same_life(ls[j], ms[j]),
        same_life(ms[j], ls[j]),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        ls[j].odcid == ms[j].odcid,
        ls[j].ids == ms[j].ids,
        ls[j].acts.len() > 0 && ms[j].acts.len() > 0,
        born(ls[j]) == born(ms[j]),
        forall|at: int| gone_by(ls[j], at) == gone_by(ms[j], at),
{
    reveal(twins);
    lemma_flip(ls[j], ms[j]);
    lemma_blind_ends(h, ls[j], ms[j]);
    reveal(same_life);
}

proof fn lemma_twin_alive(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
    ensures
        alive(h, ls, at) == alive(h, ms, at),
{
    assert(ls.len() == ms.len()) by {
        reveal(twins);
    }
    assert forall|j: int| alive(h, ls, at).contains(j) == alive(h, ms, at).contains(j) by {
        if 0 <= j < ls.len() {
            lemma_twin(h, ls, ms, j);
        }
    }
    assert(alive(h, ls, at) =~= alive(h, ms, at));
}

/// The frames that a life had before `h[at]`, but for when they came.
proof fn lemma_twin_frames(h: Seq<Ev>, l: Life, m: Life, at: int)
    requires
        same_life(l, m),
    ensures
        frames_in(h, acts_before(l, at)).len() == frames_in(h, acts_before(m, at)).len(),
        forall|i: int| 0 <= i < frames_in(h, acts_before(l, at)).len() ==> (#[trigger] frames_in(h, acts_before(l, at))[i]).f == frames_in(
            h,
            acts_before(m, at),
        )[i].f,
{
    let (a, b) = (acts_before(l, at), acts_before(m, at));
    assert(strip(a) == strip(b)) by {
        reveal(same_life);
        lemma_strip_before(l.acts, at);
        lemma_strip_before(m.acts, at);
    }
    lemma_came_in(h, a);
    lemma_came_in(h, b);
    lemma_came_strip(a);
    lemma_came_strip(b);
}

/// A token that a client gave is one that it gave.
#[verifier::spinoff_prover]
proof fn lemma_twin_token(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
        ends_in_given(h, ls, at),
    ensures
        ends_in_given(h, ms, at),
{
    let d = ev_data(h[at]);
    let (j, i) = choose|j: int, i: int| #![trigger frames_in(h, acts_before(ls[j], at))[i]]
        alive(h, ls, at).contains(j) && 0 <= i < frames_in(h, acts_before(ls[j], at)).len() && (frames_in(h, acts_before(ls[j], at))[i].f matches
            SpecFrame::NewConnectionId { reset_token, .. } && reset_token == d.skip(d.len() - 16));
    lemma_twin_alive(h, ls, ms, at);
    lemma_twin(h, ls, ms, j);
    lemma_twin_frames(h, ls[j], ms[j], at);
    assert(frames_in(h, acts_before(ms[j], at))[i].f == frames_in(h, acts_before(ls[j], at))[i].f);
}

/// `answered_ok`, by the lives without loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_answered(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        answered_ok(h, cfg, ls, at),
    ensures
        answered_ok(h, cfg, ms, at),
{
    lemma_twins(h, ls, ms);
    reveal(answered_ok);
    if !ends_in_given(h, ms, at) {
        if ends_in_given(h, ls, at) {
            lemma_twin_token(h, ls, ms, at);
        }
        if let Some(c) = rfc_reset_dcid(ev_data(h[at])) {
            if forall|j: int| #![trigger ms[j]] alive(h, ms, at).contains(j) ==> !ours(h, ms[j], acts_before(ms[j], at), c) && !issued_id(h, ms[j], c) {
                assert forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) implies !ours(h, ls[j], acts_before(ls[j], at), c) && !issued_id(
                    h,
                    ls[j],
                    c,
                ) by {
                    lemma_twin_alive(h, ls, ms, at);
                    lemma_twin(h, ls, ms, j);
                    assert(!ours(h, ms[j], acts_before(ms[j], at), c) && !issued_id(h, ms[j], c));
                    lemma_blind_acts_before(h, ls[j], ms[j], at, c);
                }
                lemma_blind_reset(h, cfg, ls, ms, at + 1);
            }
        }
    }
}

/// A datagram that opens a connection beside some lives does beside the others.
#[verifier::spinoff_prover]
proof fn lemma_twin_opens(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
        opens_conn(h, cfg, ms, at),
    ensures
        opens_conn(h, cfg, ls, at),
{
    hide(names);
    let c = dcid_of(ev_data(h[at]))->Some_0;
    assert forall|j: int| 0 <= j < ls.len() implies !names(h, cfg, #[trigger] ls[j], at, c) by {
        lemma_twin(h, ls, ms, j);
        assert(!names(h, cfg, ms[j], at, c));
        if names(h, cfg, ls[j], at, c) {
            lemma_blind_named(h, cfg, ms[j], ls[j], at, c);
        }
    }
    assert forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) implies !issued_id(h, ls[j], c) by {
        lemma_twin_alive(h, ls, ms, at);
        lemma_twin(h, ls, ms, j);
        assert(!issued_id(h, ms[j], c));
    }
}

/// The handshakes in progress are the same.
#[verifier::spinoff_prover]
proof fn lemma_twin_unfinished(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
    ensures
        unfinished(h, ls, at) == unfinished(h, ms, at),
{
    let t = tick_of(h, at);
    lemma_twin_alive(h, ls, ms, at);
    assert forall|j: int| unfinished(h, ls, at).contains(j) == unfinished(h, ms, at).contains(j) by {
        if 0 <= j < ls.len() {
            lemma_twin(h, ls, ms, j);
            lemma_blind_until(ls[j], ms[j], t);
            if until_tick(ms[j], t) is Some {
                lemma_until_value(h, ls[j], ms[j], t);
                lemma_blind(h, until_tick(ls[j], t)->0);
                lemma_blind(h, until_tick(ms[j], t)->0);
            }
        }
    }
    assert(unfinished(h, ls, at) =~= unfinished(h, ms, at));
}

/// An ID known beside some lives is beside the others.
proof fn lemma_twin_known(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int, x: Seq<u8>)
    requires
        twins(h, ls, ms),
        id_known(h, ls, at, x),
    ensures
        id_known(h, ms, at, x),
{
    let t = tick_of(h, at);
    if exists|j: int| 0 <= j < ls.len() && until_tick(#[trigger] ls[j], t) is Some && ls[j].odcid == x {
        let j = choose|j: int| 0 <= j < ls.len() && until_tick(#[trigger] ls[j], t) is Some && ls[j].odcid == x;
        lemma_twin(h, ls, ms, j);
        lemma_blind_until(ls[j], ms[j], t);
        assert(until_tick(ms[j], t) is Some && ms[j].odcid == x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_twin_fresh(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int, p: Seq<u8>)
    requires
        twins(h, ls, ms),
        twins(h, ms, ls),
    ensures
        few_fresh(h, ls, at, p) == few_fresh(h, ms, at, p),
{
    let r = vstd::set_lib::set_int_range(0, n_cands());
    let a = r.filter(|c: int| id_known(h, ls, at, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c));
    let b = r.filter(|c: int| id_known(h, ms, at, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c));
    assert forall|c: int| a.contains(c) == b.contains(c) by {
        if id_known(h, ls, at, cand(p, c)) {
            lemma_twin_known(h, ls, ms, at, cand(p, c));
        }
        if id_known(h, ms, at, cand(p, c)) {
            lemma_twin_known(h, ms, ls, at, cand(p, c));
        }
    }
    assert(a =~= b);
    reveal(few_fresh);
}

/// A draw short of IDs beside some lives is beside the others.
proof fn lemma_twin_unlucky(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
        twins(h, ms, ls),
        unlucky(h, ls, at),
    ensures
        unlucky(h, ms, at),
{
    if let Ev::Rand { bytes } = h[at] {
        lemma_twin_fresh(h, ls, ms, at, crate::io::first_of(bytes));
        lemma_twin_fresh(h, ls, ms, at, crate::io::second_of(bytes));
    }
}

/// The same, of two lists that say the same but for loss recovery's acts.
pub proof fn lemma_same_unlucky(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        unlucky(h, ls, at),
    ensures
        unlucky(h, ms, at),
{
    lemma_twins(h, ls, ms);
    lemma_twin_unlucky(h, ls, ms, at);
}

/// Who had shown itself beside some lives had beside the others.
#[verifier::spinoff_prover]
proof fn lemma_twin_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int)
    requires
        same_life(l, m),
        born(l) == born(m),
        shown(h, cfg, l, at),
    ensures
        shown(h, cfg, m, at),
{
    reveal(same_life);
    if !(token_in(h, cfg, born(l)) is Valid) {
        let n = choose|n: int| 0 <= n <= l.acts.len() && done_before(l.acts, n, at) && #[trigger] tls_over(h, cfg, l, l.acts.take(n));
        let e = crate::blind_rest::lemma_cut(l.acts, m.acts, n);
        lemma_blind_tls(h, cfg, l, m, l.acts.take(n));
        lemma_blind_tls(h, cfg, m, m, m.acts.take(e));
        assert(tls_over(h, cfg, m, m.acts.take(e)));
        lemma_twin_came(l.acts.take(n), m.acts.take(e), at);
        assert forall|i: int| 0 <= i < e && !((#[trigger] m.acts[i]) is Sent) && !(m.acts[i] is Reset) implies before(m.acts[i], at) by {
            assert(m.acts.take(e)[i] == m.acts[i]);
        }
    }
}

/// Acts that are the same but for recovery's are of what came before the same event.
proof fn lemma_twin_came(a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        strip(a) == strip(b),
        done_before(a, a.len() as int, at),
    ensures
        done_before(b, b.len() as int, at),
{
    lemma_strip_all(a, at);
    lemma_strip_all(b, at);
}

/// `done_before` is a property of the stripped acts.
proof fn lemma_strip_all(a: Seq<Act>, at: int)
    ensures
        done_before(a, a.len() as int, at) == done_before(strip(a), strip(a).len() as int, at),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_strip_all(b, at);
        assert(a =~= b.push(a.last()));
        let x = a.last();
        assert(done_before(a, a.len() as int, at) == (done_before(b, b.len() as int, at) && (x is Sent || x is Reset || before(x, at)))) by {
            assert(forall|i: int| 0 <= i < b.len() ==> a[i] == #[trigger] b[i]);
            assert(a[a.len() - 1] == x);
        }
        if !is_rec(x) {
            let (s, t) = (strip(a), strip(b));
            assert(s =~= t.push(blank(x)));
            assert(forall|i: int| 0 <= i < t.len() ==> s[i] == #[trigger] t[i]);
            assert(s[s.len() - 1] == blank(x));
        }
    }
}

/// The server was as crowded beside the others.
#[verifier::spinoff_prover]
proof fn lemma_twin_crowded(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
    ensures
        crowded(h, cfg, ls, at) == crowded(h, cfg, ms, at),
{
    lemma_twin_alive(h, ls, ms, at);
    lemma_twin_unfinished(h, ls, ms, at);
    let (a, b) = (alive(h, ls, at).filter(|j: int| shown(h, cfg, ls[j], at)), alive(h, ms, at).filter(|j: int| shown(h, cfg, ms[j], at)));
    assert forall|j: int| a.contains(j) == b.contains(j) by {
        if 0 <= j < ls.len() {
            lemma_twin(h, ls, ms, j);
            if shown(h, cfg, ls[j], at) {
                lemma_twin_shown(h, cfg, ls[j], ms[j], at);
            }
            if shown(h, cfg, ms[j], at) {
                lemma_twin_shown(h, cfg, ms[j], ls[j], at);
            }
        }
    }
    assert(a =~= b);
}

/// So the client was met beside the others.
#[verifier::spinoff_prover]
proof fn lemma_twin_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        twins(h, ls, ms),
        client_met(h, cfg, ls, at),
    ensures
        client_met(h, cfg, ms, at),
{
    hide(names);
    hide(retry_made);
    hide(token_in);
    lemma_twin_alive(h, ls, ms, at);
    lemma_twin_unfinished(h, ls, ms, at);
    lemma_twin_crowded(h, cfg, ls, ms, at);
    if begins_at(ls, at) {
        let j = choose|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 && born(#[trigger] ls[j]) == at;
        lemma_twin(h, ls, ms, j);
        assert(born(ms[j]) == at);
    } else if remembered(h, ls, at) {
        let j = choose|j: int| #[trigger] alive(h, ls, at).contains(j) && dcid_of(ev_data(h[at])) == Some(ls[j].odcid);
        lemma_twin(h, ls, ms, j);
        assert(alive(h, ms, at).contains(j));
    } else if at + 1 < h.len() && h[at + 1] is Sent && retry_ok(h, cfg, ls, at + 1) {
        let c = dcid_retried(h, at + 1);
        assert forall|j: int| 0 <= j < ms.len() implies !names(h, cfg, #[trigger] ms[j], at, c) by {
            assert(ls.len() == ms.len()) by {
                reveal(twins);
            }
            lemma_twin(h, ls, ms, j);
            assert(!names(h, cfg, ls[j], at + 1 - 1, c));
            if names(h, cfg, ms[j], at, c) {
                lemma_blind_named(h, cfg, ls[j], ms[j], at, c);
            }
        }
    }
}

/// `begun_ok`, by the lives without loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_begun(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        begun_ok(h, cfg, ls, at),
    ensures
        begun_ok(h, cfg, ms, at),
{
    hide(opens_conn);
    hide(client_met);
    hide(ends_in_given);
    lemma_twins(h, ls, ms);
    reveal(begun_ok);
    if opens_conn(h, cfg, ms, at) && !ends_in_given(h, ms, at) && !unlucky_turn(h, ms, at) {
        lemma_twin_opens(h, cfg, ls, ms, at);
        if ends_in_given(h, ls, at) {
            lemma_twin_token(h, ls, ms, at);
        }
        if unlucky_turn(h, ls, at) {
            let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
            lemma_twin_unlucky(h, ls, ms, r);
            assert(unlucky(h, ms, r));
        }
        lemma_twin_met(h, cfg, ls, ms, at);
    }
}

} // verus!

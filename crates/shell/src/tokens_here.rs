//! A datagram that the route table takes for the Stateless Reset of a slot's connection (`master::ends_in_given`; RFC 9000 §10.3.1): while the
//! connection is open the token at its end is one to take, of an ID that something was sent to and that is not retired (`dropped::slot_sound`
//! has `quic::rfc_resets::tokens_held`), and here that is said of the acts that its life had when the datagram came (`had_by`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::{alike, lemma_folds, lemma_cut};
use crate::dropped::slot_sound;
use crate::exact::*;
use crate::excused_run::view_known;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::named::later;
use crate::over::over_since;
use crate::strip::*;
use crate::theorem::*;
use crate::token_table::held_token;
use quic::datagram::PathId;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Life `j`, not over at view `s`, had by then the acts that it has there.
pub proof fn lemma_had(s: SpecServer, w: World, h: Seq<Ev>, ls: Seq<Life>, j: int)
    requires
        world_ok(s, w),
        later(s.hist.len() as int, w.ls, ls),
        s.hist.is_prefix_of(h),
        0 <= j < w.ls.len(),
        j < ls.len(),
        ticks_ok(h, ls[j]),
        !over(w.ls[j]),
    ensures
        had_by(ls[j], s.hist.len() as int, w.ls[j].acts.len() as int),
{
    let n = s.hist.len() as int;
    let (l, m) = (w.ls[j], ls[j]);
    assert(life_grows(l, m)) by {
        reveal(later);
    }
    assert(ticks_ok(s.hist, l) && owns(s.hist, w.owner, l, j));
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
    assert forall|i: int| 0 <= i < l.acts.len() implies before(#[trigger] m.acts[i], n) || m.acts[i] is Tls by {
        assert(m.acts.take(l.acts.len() as int)[i] == l.acts[i]);
        match l.acts[i] {
            Act::Opened { at, .. } => assert(takes(l.acts[i], at)),
            Act::Refused { at, .. } => assert(takes(l.acts[i], at)),
            Act::Reset { at } => assert(takes(l.acts[i], at)),
            Act::Sent { at, .. } => assert(takes(l.acts[i], at)),
            _ => {},
        }
    }
    assert forall|i: int| l.acts.len() <= i < m.acts.len() implies ((#[trigger] m.acts[i]) is Tick || m.acts[i] is Sent ==> !before(m.acts[i], n)) by {
        reveal(later);
        if let Act::Tick { at } = m.acts[i] {
            if at < n {
                assert(h[at] == s.hist[at]);
                assert(ticked(l, at));
                let e = choose|e: int| 0 <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Tick { at });
                assert(m.acts.take(l.acts.len() as int)[e] == l.acts[e]);
                assert(m.acts[e] == m.acts[i]);
            }
        }
    }
}

/// The acts of life `l`, whose connection is slot `s`'s, have the token at the end of `d` that the table holds for it.
pub proof fn lemma_held_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        d.len() >= 21,
        held_token(s.q, d.skip(d.len() - 16)),
        s.q.v_conn_spec().v_tokens_in_sync(),
    ensures
        !(s.q.h3s.conn.v_phase_spec() is Open) ==> held_to(h, l.acts, d),
        s.q.h3s.conn.v_phase_spec() is Open ==> exists|to: Addr| #[trigger] is_reset_to(h, l.acts, d, to),
{
    let (q, t) = (s.q, d.skip(d.len() - 16));
    reveal(view_known);
    reveal(slot_sound);
    let k = choose|k: [u8; 16]| #[trigger] q.v_conn_spec().cids.tokens_registered.contains(k) && k@ == t;
    if q.h3s.conn.v_phase_spec() is Open {
        assert(quic::rfc_resets::reset_told(q.h3s.conn, t)) by {
            reveal(quic::rfc_resets::tokens_held);
        }
        lemma_open_token(h, cfg, l, s, d);
    } else {
        let v = q.v_conn_spec();
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(v);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches(v, t);
        assert(quic::cid::reset_match(v.cids.peer_cids.entries(), k@));
        assert(v.v_reset_matches(t));
        lemma_closed_here(h, cfg, l, s, d);
    }
}

/// The same where the connection takes the datagram as its Stateless Reset.
#[verifier::spinoff_prover]
pub proof fn lemma_taken_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, from: Addr)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        d.len() >= 21,
        takes_token(s, d, from),
        s.q.v_conn_spec().v_tokens_in_sync(),
    ensures
        !(s.q.h3s.conn.v_phase_spec() is Open) ==> held_to(h, l.acts, d),
        s.q.h3s.conn.v_phase_spec() is Open ==> exists|to: Addr| #[trigger] is_reset_to(h, l.acts, d, to),
{
    let (q, t) = (s.q, d.skip(d.len() - 16));
    let v = q.v_conn_spec();
    reveal(takes_token);
    assert(d.subrange(d.len() - 16, d.len() as int) =~= t);
    let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from && s.q.h3s.conn.v_reset_matches_on(
        d.subrange(d.len() - 16, d.len() as int),
        p,
    );
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(v, t, p);
    quic::cid::lemma_match_on_any(v.cids.peer_cids.entries(), t, p);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches(v, t);
    if q.h3s.conn.v_phase_spec() is Open {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(v);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(v);
        let e = v.cids.peer_cids.entries();
        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 != 0 && quic::cid::tok_is(e[i].2, t);
        let x = e[i].2->0;
        assert(quic::cid::reset_match(e, x@));
        assert(v.cids.tokens_registered.contains(x));
        assert(held_token(q, t));
        lemma_held_here(h, cfg, l, s, d);
    } else {
        lemma_closed_here(h, cfg, l, s, d);
    }
}

/// Of a connection that is not open: the token of any ID it holds.
proof fn lemma_closed_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        d.len() >= 21,
        s.q.v_conn_spec().v_reset_matches(d.skip(d.len() - 16)),
        !(s.q.h3s.conn.v_phase_spec() is Open),
    ensures
        held_to(h, l.acts, d),
{
    let q = s.q;
    reveal(view_known);
    reveal(slot_sound);
    assert(pkts_told(q)) by {
        reveal(crate::why_run::led_ok);
    }
    crate::credit::lemma_in_log(h, cfg.chains, l, q.log);
    reveal(pkts_told);
    reveal(told_by);
    crate::credit::lemma_pkts_norm(raw(h, l.acts));
    crate::credit::lemma_pkts_norm(q.log);
    crate::client_reset::lemma_held_acts(h, l.acts, q, d);
}

/// The token of an ID in use.
proof fn lemma_open_token(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>)
    requires
        view_known(h, cfg, l, s),
        d.len() >= 21,
        quic::rfc_resets::reset_told(s.q.h3s.conn, d.skip(d.len() - 16)),
    ensures
        exists|to: Addr| #[trigger] is_reset_to(h, l.acts, d, to),
{
    let q = s.q;
    reveal(view_known);
    assert(pkts_told(q)) by {
        reveal(crate::why_run::led_ok);
    }
    crate::credit::lemma_in_log(h, cfg.chains, l, q.log);
    reveal(pkts_told);
    quictls::api_spec::qs_credit::lemma_rx_plain(q.h3s.conn.rx_log);
    assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
    crate::client_reset::lemma_token_acts(h, l.acts, q, d);
}

// ---- without loss recovery's acts ----------------------------------------------------------------------------------------

/// Where act `i` of `b` stands in `a`, the first `n` acts of `b` being the first `m` of `a` once both are stripped.
proof fn lemma_side(a: Seq<Act>, b: Seq<Act>, m: int, n: int, i: int) -> (k: int)
    requires
        strip(a) == strip(b),
        0 <= m <= a.len(),
        0 <= n <= b.len(),
        strip(a.take(m)) == strip(b.take(n)),
        0 <= i < b.len(),
        !is_rec(b[i]),
    ensures
        0 <= k < a.len(),
        blank(a[k]) == blank(b[i]) && !is_rec(a[k]),
        i < n <==> k < m,
{
    let k = lemma_place(a, b, i);
    if i < n {
        lemma_strip_take(b, i, n);
        if m <= k {
            lemma_strip_take(a, m, k);
        }
    } else {
        lemma_strip_take(b, n, i);
        if k < m {
            lemma_strip_take(a, k, m);
        }
    }
    k
}

/// `had_by` and `over_since` read none of them.
pub proof fn lemma_blind_had(l: Life, m: Life, at: int, e: int) -> (n: int)
    requires
        same_life(l, m),
        had_by(l, at, e),
    ensures
        had_by(m, at, n),
        alike(l, m, l.acts.take(e), m.acts.take(n)),
        over_since(l, e) ==> over_since(m, n),
{
    reveal(same_life);
    let (a, b) = (l.acts, m.acts);
    let n = lemma_cut(a, b, e);
    assert forall|i: int| 0 <= i < n implies before(#[trigger] b[i], at) || b[i] is Tls by {
        if !is_rec(b[i]) {
            let k = lemma_side(a, b, e, n, i);
            assert(before(blank(a[k]), at) == before(a[k], at) && before(blank(b[i]), at) == before(b[i], at));
        }
    }
    assert forall|i: int| n <= i < b.len() implies ((#[trigger] b[i]) is Tick || b[i] is Sent ==> !before(b[i], at)) by {
        if !is_rec(b[i]) {
            let k = lemma_side(a, b, e, n, i);
            assert(before(blank(a[k]), at) == before(a[k], at) && before(blank(b[i]), at) == before(b[i], at));
        }
    }
    if over_since(l, e) {
        assert forall|i: int| n <= i < b.len() implies !is_rx(#[trigger] b[i]) && (b[i] matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
            if !is_rec(b[i]) {
                let k = lemma_side(a, b, e, n, i);
                assert(!is_rx(a[k]));
            }
        }
    }
    n
}

/// A token that excuses a datagram by the one list of lives does by the other.
pub proof fn lemma_blind_given(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, e: int) -> (n: int)
    requires
        same_life(l, m),
        had_by(l, at, e),
    ensures
        had_by(m, at, n),
        reset_ok(h, l.acts.take(e), at) ==> reset_ok(h, m.acts.take(n), at),
        held_to(h, l.acts.take(e), ev_data(h[at])) ==> held_to(h, m.acts.take(n), ev_data(h[at])),
        life_timed(h, l) && life_timed(h, m) && crate::moved_over::over_moved(h, cfg, l, m, e, at) ==> was_over(h, cfg, m, n, at),
{
    let n = lemma_blind_had(l, m, at, e);
    if reset_ok(h, l.acts.take(e), at) {
        crate::blind_early::lemma_reset(h, cfg, l, m, l.acts.take(e), m.acts.take(n), at);
    }
    lemma_folds(h, cfg, l, m, l.acts.take(e), m.acts.take(n));
    if held_to(h, l.acts.take(e), ev_data(h[at])) {
        crate::blind_early::lemma_held(h, cfg, l, m, l.acts.take(e), m.acts.take(n), ev_data(h[at]));
    }
    reveal(was_over);
    if life_timed(h, l) && life_timed(h, m) && crate::moved_over::over_moved(h, cfg, l, m, e, at) {
        if l.acts.len() > 0 {
            assert(m.acts.take(n).is_prefix_of(m.acts));
            crate::blind_gone::lemma_rest_end(h, cfg, l, m, l.acts.take(e), m.acts.take(n), at);
        } else {
            // a life with no act is its own whole one
            assert(m.acts =~= l.acts && m == l && n == e) by {
                reveal(same_life);
                crate::strip::lemma_strip_len(l.acts);
                crate::strip::lemma_strip_len(m.acts);
            }
        }
    }
    n
}

} // verus!

//! The conjuncts of the master theorem that are proved (`master::accounts_woven`) read nothing of loss recovery's acts: lives that keep
//! them keep them with those acts put in (`strip::same_lives`). One lemma a conjunct.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, rfc_retry_packet};
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// Act `i` of `m` in `l`, and what came before it.
pub proof fn lemma_same_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int) -> (n: int)
    requires
        same_life(l, m),
        0 <= i < m.acts.len(),
        !is_rec(m.acts[i]),
    ensures
        0 <= n < l.acts.len(),
        blank(l.acts[n]) == blank(m.acts[i]),
        strip(l.acts.take(n)) == strip(m.acts.take(i)),
        frames_in(h, l.acts.take(n)) == frames_in(h, m.acts.take(i)),
        frames_out(h, l.acts.take(n)) == frames_out(h, m.acts.take(i)),
        tls(h, cfg, l, l.acts.take(n)) == tls(h, cfg, m, m.acts.take(i)),
        l.acts[n] is Sent ==> l.acts[n] == m.acts[i],
        last_tick(l.acts.take(n)) == last_tick(m.acts.take(i)),
{
    reveal(same_life);
    let n = lemma_place(l.acts, m.acts, i);
    let (a, b) = (l.acts.take(n), m.acts.take(i));
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, m, l, b);
    n
}

pub proof fn lemma_flip(l: Life, m: Life)
    requires
        same_life(l, m),
    ensures
        same_life(m, l),
{
    reveal(same_life);
}

/// `until_tick`, of a tick that both have: what came before it is the same once stripped.
pub proof fn lemma_blind_until(l: Life, m: Life, at: int)
    requires
        same_life(l, m),
    ensures
        until_tick(l, at) is Some <==> until_tick(m, at) is Some,
{
    if until_tick(m, at) is Some {
        lemma_until(l, m, at);
    }
    if until_tick(l, at) is Some {
        lemma_flip(l, m);
        lemma_until(m, l, at);
    }
}

proof fn lemma_until(l: Life, m: Life, at: int)
    requires
        same_life(l, m),
        until_tick(m, at) is Some,
    ensures
        until_tick(l, at) is Some,
{
    let i = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at });
    reveal(same_life);
    let n = lemma_place(l.acts, m.acts, i);
    assert(l.acts[n] == (Act::Tick { at }));
}

/// The birth and the end.
pub proof fn lemma_blind_ends(h: Seq<Ev>, l: Life, m: Life)
    requires
        same_life(l, m),
    ensures
        l.acts.len() > 0 <==> m.acts.len() > 0,
        l.acts.len() > 0 ==> born(l) == born(m),
        before_gone(l) == before_gone(m),
        last_tick(l.acts) == last_tick(m.acts),
        forall|at: int| gone_by(l, at) == gone_by(m, at),
{
    reveal(same_life);
    lemma_blind(h, l.acts);
    lemma_blind(h, m.acts);
    lemma_strip_len(l.acts);
    lemma_strip_len(m.acts);
    if l.acts.len() > 0 && l.acts.last() is Gone {
        assert(strip(l.acts).last() == l.acts.last());
        assert(strip(m.acts).last() == m.acts.last());
    }
}

pub(crate) proof fn lemma_blind_timed(h: Seq<Ev>, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
    ensures
        life_timed(h, m),
{
    lemma_blind_ends(h, l, m);
    assert forall|i: int, j: int| 0 <= i < j < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Tick { at } ==> ((#[trigger] m.acts[j]) matches Act::Tick {
        at: b,
    } ==> at < b)) by {
        if m.acts[i] is Tick && m.acts[j] is Tick {
            reveal(same_life);
            let n = lemma_place(l.acts, m.acts, i);
            let k = lemma_place(l.acts, m.acts, j);
            lemma_place_order(l.acts, m.acts, i, j, n, k);
            assert(l.acts[n] == m.acts[i] && l.acts[k] == m.acts[j]);
        }
    }
    assert forall|at: int| born(m) < at < h.len() && #[trigger] h[at] is Clock implies until_tick(m, at) is Some || (before_gone(m) matches Some(b) && b
        < at) by {
        lemma_blind_until(l, m, at);
    }
}

proof fn lemma_blind_rise(h: Seq<Ev>, l: Life, m: Life)
    requires
        same_life(l, m),
        numbers_rise(h, l),
    ensures
        numbers_rise(h, m),
{
    reveal(same_life);
    lemma_blind(h, l.acts);
    lemma_blind(h, m.acts);
}

proof fn lemma_blind_credit(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        credit_kept(h, cfg, l),
    ensures
        credit_kept(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_within(
        h,
        cfg,
        m,
        m.acts.take(i),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            let (t, to, a, b) = (ev_now(h[at]), ev_peer(h[at]), l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_within(h, cfg, l, a, t, to, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_within(
                tls(h, cfg, m, b).1,
                frames_in(h, b),
                sent_before(h, b, t, to, ps, j, x),
                #[trigger] fr_at(ps, j, x),
            ) by {
                assert(sent_before(h, b, t, to, ps, j, x) == sent_before(h, a, t, to, ps, j, x));
            }
        }
    }
}

pub proof fn lemma_blind_sealing(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, g: nat)
    ensures
        pkts(h, strip(a)) == pkts(h, a),
        sealed(strip(a), k, g) == sealed(a, k, g),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = strip(a.drop_last());
        lemma_blind_sealing(h, a.drop_last(), k, g);
        assert(b.push(blank(a.last())).drop_last() =~= b);
    } else {
        assert(strip(a) =~= a);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        room_kept(h, l),
    ensures
        room_kept(h, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, gens } ==> room_for(h, m.acts.take(i), ps, gens)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(room_for(h, a, ps, gens));
            lemma_blind_sealing(h, a, PacketKind::OneRtt, 0);
            lemma_blind_sealing(h, b, PacketKind::OneRtt, 0);
            assert forall|j: int| 0 <= j < ps.len() implies sealed(b, (#[trigger] ps[j]).kind, gens[j]) == sealed(a, ps[j].kind, gens[j]) by {
                lemma_blind_sealing(h, a, ps[j].kind, gens[j]);
                lemma_blind_sealing(h, b, ps[j].kind, gens[j]);
            }
        }
    }
}

proof fn lemma_blind_numbered(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        ids_numbered(h, l),
    ensures
        ids_numbered(h, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_numbered(
        h,
        m.acts.take(i),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            let (t, to, a, b) = (ev_now(h[at]), ev_peer(h[at]), l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_numbered(h, a, t, to, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies ((#[trigger] fr_at(ps, j, x)).f matches
                SpecFrame::NewConnectionId { seq, cid, .. } ==> id_numbered(sent_before(h, b, t, to, ps, j, x), seq, cid)) by {
                assert(sent_before(h, b, t, to, ps, j, x) == sent_before(h, a, t, to, ps, j, x));
            }
        }
    }
}

/// The packets a life opened are the same.
pub proof fn lemma_blind_opened(a: Seq<Act>, b: Seq<Act>, k: PacketKind, pn: u64)
    requires
        strip(a) == strip(b),
        was_opened(a, k, pn),
    ensures
        was_opened(b, k, pn),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn);
    let n = lemma_place(b, a, i);
    assert(b[n] is Opened);
}

proof fn lemma_blind_caused(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        causes_kept(h, l),
    ensures
        causes_kept(h, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_caused(h, m.acts.take(i), ps)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_caused(h, a, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_caused(
                b,
                frames_in(h, b),
                ps[j].kind,
                #[trigger] ps[j].frames[x],
            ) by {
                let (k, f) = (ps[j].kind, ps[j].frames[x]);
                assert(frame_caused(a, frames_in(h, a), k, f));
                if let SpecFrame::Ack(y) = f {
                    assert forall|q: u64| #[trigger] ack_contains(y, q) implies was_opened(b, k, q) by {
                        lemma_blind_opened(a, b, k, q);
                    }
                }
            }
        }
    }
}

proof fn lemma_blind_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, g: nat)
    requires
        l.odcid == m.odcid,
        tls(h, cfg, l, a) == tls(h, cfg, m, b),
    ensures
        keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, m, b, k, g),
{
}

proof fn lemma_blind_wire(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        forall|k: PacketKind, g: nat| keys_of(h, cfg, l, a, k, g) == #[trigger] keys_of(h, cfg, m, b, k, g),
    ensures
        wire(h, cfg, l, a, ps, gens) == wire(h, cfg, m, b, ps, gens),
    decreases ps.len(),
{
    hide(keys_of);
    if ps.len() > 0 && gens.len() == ps.len() {
        lemma_blind_wire(h, cfg, l, m, a, b, ps.drop_last(), gens.drop_last());
        assert(keys_of(h, cfg, l, a, ps.last().kind, gens.last()) == keys_of(h, cfg, m, b, ps.last().kind, gens.last()));
    }
}

proof fn lemma_blind_wired(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_wired(h, cfg, l),
    ensures
        dgrams_wired(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, gens } ==> wired_ok(
        h,
        cfg,
        m,
        m.acts.take(i),
        at,
        ps,
        gens,
    )) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            assert(wired_ok(h, cfg, l, l.acts.take(n), at, ps, gens));
            assert(l.odcid == m.odcid) by {
                reveal(same_life);
            }
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert forall|k: PacketKind, g: nat| keys_of(h, cfg, l, a, k, g) == #[trigger] keys_of(h, cfg, m, b, k, g) by {
                lemma_blind_keys(h, cfg, l, m, a, b, k, g);
            }
            lemma_blind_wire(h, cfg, l, m, a, b, ps, gens);
        }
    }
}

/// An act that takes an event does in both.
proof fn lemma_blind_takes(l: Life, m: Life, i: int, at: int) -> (n: int)
    requires
        same_life(l, m),
        0 <= i < m.acts.len(),
        takes(m.acts[i], at),
    ensures
        0 <= n < l.acts.len(),
        takes(l.acts[n], at),
{
    reveal(same_life);
    lemma_place(l.acts, m.acts, i)
}

proof fn lemma_blind_owned(ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        owned_once(ls),
    ensures
        owned_once(ms),
{
    reveal(same_lives);
    assert forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ms[j].acts[i], at), takes(ms[k].acts[m], at)]
        0 <= j < ms.len() && 0 <= k < ms.len() && 0 <= i < ms[j].acts.len() && 0 <= m < ms[k].acts.len() && takes(ms[j].acts[i], at) && takes(
            ms[k].acts[m],
            at,
        ) implies j == k by {
        assert(same_life(ls[j], ms[j]) && same_life(ls[k], ms[k]));
        let x = lemma_blind_takes(ls[j], ms[j], i, at);
        let y = lemma_blind_takes(ls[k], ms[k], m, at);
        assert(takes(ls[j].acts[x], at) && takes(ls[k].acts[y], at));
    }
}

proof fn lemma_blind_by_life(ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
    ensures
        sent_by_life(ls, at) == sent_by_life(ms, at),
{
    reveal(same_lives);
    if sent_by_life(ls, at) {
        let (j, i) = choose|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && takes(ls[j].acts[i], at);
        assert(same_life(ls[j], ms[j]));
        lemma_flip(ls[j], ms[j]);
        let n = lemma_blind_takes(ms[j], ls[j], i, at);
        assert(takes(ms[j].acts[n], at));
    }
    if sent_by_life(ms, at) {
        let (j, i) = choose|j: int, i: int| #![trigger ms[j].acts[i]] 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() && takes(ms[j].acts[i], at);
        assert(same_life(ls[j], ms[j]));
        let n = lemma_blind_takes(ls[j], ms[j], i, at);
        assert(takes(ls[j].acts[n], at));
    }
}

/// A draw given to TLS.
proof fn lemma_blind_draw(l: Life, m: Life, i: int) -> (n: int)
    requires
        same_life(l, m),
        0 <= i < m.acts.len(),
        m.acts[i] is Tls,
    ensures
        0 <= n < l.acts.len(),
        l.acts[n] == m.acts[i],
{
    reveal(same_life);
    lemma_place(l.acts, m.acts, i)
}

proof fn lemma_blind_draws(ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        draws_apart(ls),
    ensures
        draws_apart(ms),
{
    reveal(same_lives);
    assert forall|j: int, k: int| 0 <= j < k < ms.len() implies rand_apart(#[trigger] ms[j], #[trigger] ms[k]) by {
        let (l, m) = (ls[j], ls[k]);
        assert(same_life(l, ms[j]) && same_life(m, ms[k]));
        assert(rand_apart(l, m));
        assert(ms[j].ids == l.ids && ms[k].ids == m.ids && ms[j].chals == l.chals && ms[k].chals == m.chals) by {
            reveal(same_life);
        }
        assert forall|x: int, y: int| #![trigger ms[j].acts[x], ms[k].acts[y]]
            0 <= x < ms[j].acts.len() && 0 <= y < ms[k].acts.len() implies (ms[j].acts[x] matches Act::Tls { rand: p, .. } ==> (ms[k].acts[y] matches
            Act::Tls { rand: q, .. } ==> p != q)) by {
            if ms[j].acts[x] is Tls && ms[k].acts[y] is Tls {
                let n = lemma_blind_draw(l, ms[j], x);
                let o = lemma_blind_draw(m, ms[k], y);
                assert(l.acts[n] is Tls && m.acts[o] is Tls);
            }
        }
    }
}

proof fn lemma_blind_resets(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        resets_apart(h, cfg, ls),
    ensures
        resets_apart(h, cfg, ms),
{
    assert forall|at: int, q: int, j: int, i: int| #![trigger reset_drew(h, cfg, at, q), ms[j].acts[i]]
        0 <= at < h.len() && h[at] is Sent && !sent_by_life(ms, at) && reset_drew(h, cfg, at, q) && 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() implies (
    ms[j].acts[i] matches Act::Tls { rand, .. } ==> rand != q) by {
        lemma_blind_by_life(ls, ms, at);
        reveal(same_lives);
        assert(same_life(ls[j], ms[j]));
        if ms[j].acts[i] is Tls {
            let n = lemma_blind_draw(ls[j], ms[j], i);
            assert(ls[j].acts[n] == ms[j].acts[i]);
        }
    }
}

/// The acts before `h[at]`, stripped.
pub proof fn lemma_strip_before(a: Seq<Act>, at: int)
    ensures
        strip(a.filter(|x: Act| before(x, at))) == strip(a).filter(|x: Act| before(x, at)),
    decreases a.len(),
{
    let p = |x: Act| before(x, at);
    reveal(Seq::filter);
    if a.len() > 0 {
        let (b, x) = (a.drop_last(), a.last());
        lemma_strip_before(b, at);
        assert(before(blank(x), at) == before(x, at));
        if !is_rec(x) {
            assert(strip(a).drop_last() =~= strip(b));
            assert(strip(a).last() == blank(x));
            if before(x, at) {
                assert(b.filter(p).push(x).drop_last() =~= b.filter(p));
            }
        } else {
            assert(b.filter(p).push(x).drop_last() =~= b.filter(p));
        }
    }
}

/// `issued_to`, by what is left of the acts.
proof fn lemma_blind_issued(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: Seq<u8>)
    requires
        strip(a) == strip(b),
        issued_to(h, a, c),
    ensures
        issued_to(h, b, c),
{
    lemma_blind_out(h, a);
    lemma_blind_out(h, b);
    if exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c;
        let n = lemma_place(b, a, i);
        assert(b[n]->Sent_ps[j].scid == c);
    }
}

/// `lemma_blind` for the frames sent, whatever the first act is.
pub(crate) proof fn lemma_blind_out(h: Seq<Ev>, a: Seq<Act>)
    ensures
        frames_out(h, a) == frames_out(h, strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_blind_out(h, b);
        if is_rec(a.last()) {
            assert(frames_out(h, b) + Seq::<Fr>::empty() =~= frames_out(h, b));
        } else {
            assert(strip(a).drop_last() =~= strip(b));
        }
    }
}

/// Whether a connection given up or alive issued `c`.
pub proof fn lemma_blind_acts_before(h: Seq<Ev>, l: Life, m: Life, at: int, c: Seq<u8>)
    requires
        same_life(l, m),
    ensures
        issued_to(h, acts_before(l, at), c) == issued_to(h, acts_before(m, at), c),
{
    reveal(same_life);
    lemma_strip_before(l.acts, at);
    lemma_strip_before(m.acts, at);
    let (a, b) = (acts_before(l, at), acts_before(m, at));
    assert(strip(a) == strip(b));
    if issued_to(h, a, c) {
        lemma_blind_issued(h, a, b, c);
    }
    if issued_to(h, b, c) {
        lemma_blind_issued(h, b, a, c);
    }
}

pub proof fn lemma_blind_given_use(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: Seq<u8>)
    requires
        strip(a) == strip(b),
        starts(a),
        starts(b),
        given_in_use(h, a, c),
    ensures
        given_in_use(h, b, c),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    if exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c;
        let n = lemma_place(b, a, i);
        assert(b[n]->Sent_ps[j].scid == c);
    }
}

/// `until_tick` by value, for a life whose clock reads rise.
pub proof fn lemma_until_value(h: Seq<Ev>, l: Life, m: Life, at: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        until_tick(m, at) is Some,
    ensures
        until_tick(l, at) is Some,
        strip(until_tick(l, at)->0) == strip(until_tick(m, at)->0),
        starts(until_tick(l, at)->0) && starts(until_tick(m, at)->0),
{
    reveal(same_life);
    let i = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at });
    let n = lemma_place(l.acts, m.acts, i);
    assert(l.acts[n] == (Act::Tick { at }));
    let k = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
    assert(k == n) by {
        if k < n {
            assert(l.acts[k] is Tick && l.acts[n] is Tick);
        } else if n < k {
            assert(l.acts[n] is Tick && l.acts[k] is Tick);
        }
    }
}

pub(crate) proof fn lemma_blind_names(h: Seq<Ev>, l: Life, m: Life, at: int, c: Seq<u8>)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        names_given(h, m, at, c),
    ensures
        names_given(h, l, at, c),
{
    lemma_blind_ends(h, l, m);
    let t = tick_of(h, at);
    lemma_blind_until(l, m, t);
    if until_tick(m, t) is Some {
        lemma_until_value(h, l, m, t);
        lemma_blind_given_use(h, until_tick(m, t)->0, until_tick(l, t)->0, c);
    } else {
        lemma_blind_acts_before(h, l, m, at, c);
    }
}

pub proof fn lemma_blind_reset(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        stateless_reset(h, cfg, ls, at),
    ensures
        stateless_reset(h, cfg, ms, at),
{
    reveal(same_lives);
    assert forall|j: int| #![trigger ms[j]] alive(h, ms, at - 1).contains(j) implies !issued_to(
        h,
        acts_before(ms[j], at - 1),
        quic::stateless::rfc_reset_dcid(ev_data(h[at - 1]))->Some_0,
    ) by {
        assert(same_life(ls[j], ms[j]));
        lemma_blind_ends(h, ls[j], ms[j]);
        assert(ls[j].acts.len() > 0) by {
            assert(life_timed(h, ls[j]));
        }
        assert(alive(h, ls, at - 1).contains(j));
        lemma_blind_acts_before(h, ls[j], ms[j], at - 1, quic::stateless::rfc_reset_dcid(ev_data(h[at - 1]))->Some_0);
    }
}

/// A refusing close's reason holds beside the others.
#[verifier::spinoff_prover]
proof fn lemma_blind_closed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        close_made(h, cfg, ls, at),
    ensures
        close_made(h, cfg, ms, at),
{
    reveal(close_made);
    crate::blind_recv::lemma_twins(h, ls, ms);
    crate::blind_recv::lemma_twin_crowded(h, cfg, ls, ms, at - 1);
}

proof fn lemma_blind_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        sent_for(h, cfg, ls, at),
    ensures
        sent_for(h, cfg, ms, at),
{
    lemma_blind_by_life(ls, ms, at);
    reveal(same_lives);
    if retry_made(h, cfg, at) && forall|j: int| 0 <= j < ls.len() ==> !names_given(h, #[trigger] ls[j], at - 1, dcid_retried(h, at)) {
        assert forall|j: int| 0 <= j < ms.len() implies !names_given(h, #[trigger] ms[j], at - 1, dcid_retried(h, at)) by {
            assert(same_life(ls[j], ms[j]));
            if names_given(h, ms[j], at - 1, dcid_retried(h, at)) {
                lemma_blind_names(h, ls[j], ms[j], at - 1, dcid_retried(h, at));
            }
        }
    } else if close_made(h, cfg, ls, at) && forall|j: int| 0 <= j < ls.len() ==> !names_given(h, #[trigger] ls[j], at - 1, dcid_retried(h, at)) {
        lemma_blind_closed(h, cfg, ls, ms, at);
        assert forall|j: int| 0 <= j < ms.len() implies !names_given(h, #[trigger] ms[j], at - 1, dcid_retried(h, at)) by {
            assert(same_life(ls[j], ms[j]));
            if names_given(h, ms[j], at - 1, dcid_retried(h, at)) {
                lemma_blind_names(h, ls[j], ms[j], at - 1, dcid_retried(h, at));
            }
        }
    } else if stateless_reset(h, cfg, ls, at) {
        lemma_blind_reset(h, cfg, ls, ms, at);
    }
}

/// Whether a Handshake packet was opened.
proof fn lemma_blind_discarded(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        discarded(h, cfg, l, a, PacketKind::Initial),
    ensures
        discarded(h, cfg, m, b, PacketKind::Initial),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
    let n = lemma_place(b, a, i);
    assert(b[n] is Opened);
}

proof fn lemma_blind_close(l: Life, m: Life)
    requires
        same_life(l, m),
        close_last(l),
    ensures
        close_last(m),
{
    reveal(same_life);
    assert forall|i: int, j: int| #![trigger m.acts[i], m.acts[j]]
        0 <= i < j < m.acts.len() && m.acts[i] is Sent && m.acts[j] is Sent && has_close(m.acts[i]->Sent_ps) implies close_again(
        m.acts[i]->Sent_ps,
        m.acts[j]->Sent_ps,
    ) by {
        let n = lemma_place(l.acts, m.acts, i);
        let k = lemma_place(l.acts, m.acts, j);
        lemma_place_order(l.acts, m.acts, i, j, n, k);
        assert(l.acts[n] == m.acts[i] && l.acts[k] == m.acts[j]);
    }
}

/// An ID in use of `m` is one of `l`.
proof fn lemma_blind_in_use(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, c: Seq<u8>)
    requires
        same_life(l, m),
        in_use(h, cfg, m, m.acts, c),
    ensures
        in_use(h, cfg, l, l.acts, c),
{
    reveal(same_life);
    if given_in_use(h, m.acts, c) {
        lemma_blind_given_use(h, m.acts, l.acts, c);
    } else if discarded(h, cfg, l, l.acts, PacketKind::Initial) {
        lemma_blind_discarded(h, cfg, l, m, l.acts, m.acts);
    }
}

proof fn lemma_blind_apart(h: Seq<Ev>, cfg: SpecConfig, l: Life, l2: Life, m: Life, m2: Life)
    requires
        same_life(l, m),
        same_life(l2, m2),
        l.acts.len() > 0 && l2.acts.len() > 0 && m.acts.len() > 0 && m2.acts.len() > 0,
        ids_apart(h, cfg, l, l2),
    ensures
        ids_apart(h, cfg, m, m2),
{
    if !(m.acts.last() is Gone) && !(m2.acts.last() is Gone) {
        assert(!(l.acts.last() is Gone) && !(l2.acts.last() is Gone)) by {
            reveal(same_life);
        }
        assert forall|c: Seq<u8>| #[trigger] in_use(h, cfg, m, m.acts, c) implies !in_use(h, cfg, m2, m2.acts, c) by {
            lemma_blind_in_use(h, cfg, l, m, c);
            if in_use(h, cfg, m2, m2.acts, c) {
                lemma_blind_in_use(h, cfg, l2, m2, c);
            }
        }
    }
}

pub(crate) proof fn lemma_blind_names_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, c: Seq<u8>)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        names_first(h, cfg, m, at, c),
    ensures
        names_first(h, cfg, l, at, c),
{
    lemma_blind_ends(h, l, m);
    assert(l.odcid == m.odcid) by {
        reveal(same_life);
    }
    let t = tick_of(h, at);
    lemma_blind_until(l, m, t);
    if until_tick(m, t) is Some {
        lemma_until_value(h, l, m, t);
        let (a, b) = (until_tick(l, t)->0, until_tick(m, t)->0);
        if discarded(h, cfg, l, a, PacketKind::Initial) {
            lemma_blind_discarded(h, cfg, l, m, a, b);
        }
    }
}

proof fn lemma_blind_first(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        retry_first(h, cfg, ls, at),
    ensures
        retry_first(h, cfg, ms, at),
{
    hide(life_timed);
    lemma_blind_by_life(ls, ms, at);
    reveal(same_lives);
    if sent_by_life(ls, at) || versions_told(h, at) {
    } else if close_made(h, cfg, ls, at) {
        lemma_blind_closed(h, cfg, ls, ms, at);
    } else if stateless_reset(h, cfg, ls, at) {
        lemma_blind_reset(h, cfg, ls, ms, at);
    } else {
        assert forall|j: int| 0 <= j < ms.len() implies !names_first(h, cfg, #[trigger] ms[j], at - 1, dcid_retried(h, at)) by {
            assert(same_life(ls[j], ms[j]) && life_timed(h, ls[j]));
            if names_first(h, cfg, ms[j], at - 1, dcid_retried(h, at)) {
                lemma_blind_names_first(h, cfg, ls[j], ms[j], at - 1, dcid_retried(h, at));
            }
        }
        lemma_blind_retry_apart(h, cfg, ls, ms, at);
        lemma_blind_once(h, ls, ms, at);
    }
}

/// What the turn of a Retry gives elsewhere.
#[verifier::spinoff_prover]
proof fn lemma_blind_once(h: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        retry_once(h, ls, at),
    ensures
        retry_once(h, ms, at),
{
    reveal(retry_once);
    reveal(same_lives);
    assert forall|c: Seq<u8>| #[trigger] retry_gives(h, at, c) implies {
        &&& forall|b: int| 0 < b < at && tick_of(h, b) == tick_of(h, at) && h[b] is Sent && !sent_by_life(ms, b) ==> !#[trigger] retry_gives(h, b, c)
        &&& forall|j: int| 0 <= j < ms.len() && tick_of(h, born(#[trigger] ms[j])) == tick_of(h, at) ==> !issued_id(h, ms[j], c)
    } by {
        assert forall|b: int| 0 < b < at && tick_of(h, b) == tick_of(h, at) && h[b] is Sent && !sent_by_life(ms, b) implies !#[trigger] retry_gives(h, b, c) by {
            lemma_blind_by_life(ls, ms, b);
        }
        assert forall|j: int| 0 <= j < ms.len() && tick_of(h, born(#[trigger] ms[j])) == tick_of(h, at) implies !issued_id(h, ms[j], c) by {
            let (l, m) = (ls[j], ms[j]);
            assert(same_life(l, m));
            lemma_blind_ends(h, l, m);
            assert(l.ids == m.ids) by {
                reveal(same_life);
            }
            if l.acts.len() == 0 {
                assert(l.acts =~= m.acts);
            }
            assert(!issued_id(h, l, c));
        }
    }
}

pub proof fn lemma_blind_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, at: int, c: Seq<u8>)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        names(h, cfg, m, at, c),
    ensures
        names(h, cfg, l, at, c),
{
    if names_first(h, cfg, m, at, c) {
        lemma_blind_names_first(h, cfg, l, m, at, c);
    } else {
        lemma_blind_names(h, l, m, at, c);
    }
}

proof fn lemma_blind_retry_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        same_lives(ls, ms),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        retry_apart(h, cfg, ls, at),
    ensures
        retry_apart(h, cfg, ms, at),
{
    hide(names);
    reveal(same_lives);
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    assert forall|c: Seq<u8>, t: Seq<u8>, j: int| #![trigger rfc_retry_packet(scid, c, t, dcid), ms[j]]
        c.len() <= 20 && ev_data(h[at]) == rfc_retry_packet(scid, c, t, dcid) && 0 <= j < ms.len() implies !names(h, cfg, ms[j], at - 1, c) by {
        assert(same_life(ls[j], ms[j]) && life_timed(h, ls[j]));
        assert(!names(h, cfg, ls[j], at - 1, c));
        if names(h, cfg, ms[j], at - 1, c) {
            lemma_blind_named(h, cfg, ls[j], ms[j], at - 1, c);
        }
    }
}

// B6.

proof fn lemma_blind_unsent(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    ensures
        unsent_to(h, strip(a), to) == strip(unsent_to(h, a, to)),
    decreases a.len(),
{
    reveal_with_fuel(unsent_to, 2);
    if a.len() > 0 {
        let b = strip(a.drop_last());
        lemma_blind_unsent(h, a.drop_last(), to);
        assert(b.push(blank(a.last())).drop_last() =~= b);
        let s = unsent_to(h, a.drop_last(), to);
        assert(s.push(a.last()).drop_last() =~= s);
    }
}

pub proof fn lemma_blind_to(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    ensures
        bytes_to(h, strip(a), to) == bytes_to(h, a, to),
        since_drop(h, strip(a), to) == strip(since_drop(h, a, to)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = strip(a.drop_last());
        lemma_blind_to(h, a.drop_last(), to);
        assert(b.push(blank(a.last())).drop_last() =~= b);
        let s = since_drop(h, a.drop_last(), to);
        assert(s.push(a.last()).drop_last() =~= s);
        lemma_blind_unsent(h, a.drop_last(), to);
    }
}

/// The frames received, whenever they came.
pub open spec fn came_in(a: Seq<Act>) -> Seq<SpecFrame>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        came_in(a.drop_last()) + match a.last() {
            Act::Opened { p, .. } => p.frames,
            _ => Seq::empty(),
        }
    }
}

pub proof fn lemma_came_in(h: Seq<Ev>, a: Seq<Act>)
    ensures
        came_in(a).len() == frames_in(h, a).len(),
        forall|i: int| 0 <= i < came_in(a).len() ==> (#[trigger] frames_in(h, a)[i]).f == came_in(a)[i],
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_came_in(h, a.drop_last());
    }
}

pub proof fn lemma_came_strip(a: Seq<Act>)
    ensures
        came_in(strip(a)) == came_in(a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = strip(a.drop_last());
        lemma_came_strip(a.drop_last());
        assert(b.push(blank(a.last())).drop_last() =~= b);
        assert(came_in(a.drop_last()) + Seq::<SpecFrame>::empty() =~= came_in(a.drop_last()));
    }
}

pub proof fn lemma_blind_asks(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    ensures
        asks_sent_to(h, strip(a), to) == asks_sent_to(h, a, to),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_blind_asks(h, a.drop_last(), to);
        let b = strip(a.drop_last());
        assert(b.push(blank(a.last())).drop_last() =~= b);
        assert(asks_sent_to(h, a.drop_last(), to) + Seq::<(Seq<u8>, bool)>::empty() =~= asks_sent_to(h, a.drop_last(), to));
    }
}

/// An answer that counted in `a` counts in `b`.
pub proof fn lemma_blind_answered(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr, full: bool)
    requires
        strip(a) == strip(b),
        answered_in(h, a, to, full),
    ensures
        answered_in(h, b, to, full),
{
    reveal(answered_in);
    let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(
        h, a.take(i), to, d, full);
    let n = lemma_place(b, a, i);
    assert(answered_by(b[n], d));
    lemma_blind_asks(h, a.take(i), to);
    lemma_blind_asks(h, b.take(n), to);
    // nor does another address count it in `b`
    reveal(counted_elsewhere);
    assert forall|x: Addr| x != to implies !#[trigger] counted_at(h, since_drop(h, b.take(n), x), x, d, false) by {
        lemma_blind_to(h, a.take(i), x);
        lemma_blind_to(h, b.take(n), x);
        lemma_blind_asks(h, since_drop(h, a.take(i), x), x);
        lemma_blind_asks(h, since_drop(h, b.take(n), x), x);
        assert(!counted_at(h, since_drop(h, a.take(i), x), x, d, false));
    }
    assert(answer_counts(h, b.take(n), to, d, full));
}

/// An address validated by `a` is by `b`.
pub proof fn lemma_blind_valid(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        strip(a) == strip(b),
        validated(h, a, to),
    ensures
        validated(h, b, to),
{
    if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        let n = lemma_place(b, a, i);
        assert(b[n] is Opened);
    } else {
        lemma_blind_to(h, a, to);
        lemma_blind_to(h, b, to);
        lemma_blind_answered(h, since_drop(h, a, to), since_drop(h, b, to), to, false);
    }
}

/// No packet opened after a Handshake packet.
proof fn lemma_blind_hs_ends(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        hs_ends(a),
    ensures
        hs_ends(b),
{
    assert forall|i: int, j: int| 0 <= i < j < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake) implies !((
    #[trigger] b[j]) is Opened) by {
        if b[j] is Opened {
            let n = lemma_place(a, b, i);
            let k = lemma_place(a, b, j);
            lemma_place_order(a, b, i, j, n, k);
            assert(a[n] is Opened && a[k] is Opened);
        }
    }
}

proof fn lemma_blind_came(h: Seq<Ev>, l: Life, m: Life, at: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        came_for(h, l, at),
    ensures
        came_for(h, m, at),
{
    lemma_blind_ends(h, l, m);
    assert(l.odcid == m.odcid && l.ids == m.ids) by {
        reveal(same_life);
    }
    if at != born(l) {
        let c = dcid_of(ev_data(h[at]))->0;
        if id_drawn_by(h, l, at, c) {
            assert(id_drawn_by(h, m, at, c));
        } else {
            let t = tick_of(h, at);
            lemma_blind_until(l, m, t);
            if until_tick(l, t) is Some {
                lemma_until_value(h, l, m, t);
                lemma_blind_hs_ends(until_tick(l, t)->0, until_tick(m, t)->0);
            }
        }
    }
}

pub proof fn lemma_blind_came_same(h: Seq<Ev>, l: Life, m: Life, at: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
    ensures
        came_for(h, l, at) == came_for(h, m, at),
{
    lemma_flip(l, m);
    if came_for(h, l, at) {
        lemma_blind_came(h, l, m, at);
    }
    if came_for(h, m, at) {
        lemma_blind_came(h, m, l, at);
    }
}

proof fn lemma_blind_for(h: Seq<Ev>, l: Life, m: Life, n: nat, from: Addr)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
    ensures
        bytes_for(h, m, n, from) == bytes_for(h, l, n, from),
    decreases n,
{
    hide(came_for);
    if 0 < n <= h.len() {
        lemma_blind_for(h, l, m, (n - 1) as nat, from);
        lemma_blind_came_same(h, l, m, n - 1);
    }
}

/// So the packets that came for the connection are as many.
pub proof fn lemma_blind_packets(h: Seq<Ev>, l: Life, m: Life, n: nat)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
    ensures
        packets_for(h, m, n) == packets_for(h, l, n),
    decreases n,
{
    hide(came_for);
    if 0 < n <= h.len() {
        lemma_blind_packets(h, l, m, (n - 1) as nat);
        lemma_blind_came_same(h, l, m, n - 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_amp(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        amp_kept(h, cfg, l),
    ensures
        amp_kept(h, cfg, m),
{
    hide(life_timed);
    hide(validated);
    lemma_blind_ends(h, l, m);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, .. } ==> amp_ok(h, cfg, m, m.acts.take(i), at)) by {
        if let Act::Sent { at, .. } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            let (a, b, to) = (l.acts.take(n), m.acts.take(i), ev_peer(h[at]));
            assert(l.acts[n] == m.acts[i]);
            assert(amp_ok(h, cfg, l, a, at));
            lemma_blind_to(h, a, to);
            lemma_blind_to(h, b, to);
            lemma_blind_for(h, l, m, at as nat, to);
            if validated(h, a, to) {
                lemma_blind_valid(h, a, b, to);
            }
        }
    }
}

/// What HTTP/3 had read, and TLS been given.
pub proof fn lemma_blind_reads(a: Seq<Act>, id: u64, lv: Level)
    ensures
        h3_read(a, id) == h3_read(strip(a), id),
        tls_fed(a, lv) == tls_fed(strip(a), lv),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_blind_reads(a.drop_last(), id, lv);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

pub proof fn lemma_blind_replied(a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        was_replied(a, id),
    ensures
        was_replied(b, id),
{
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id });
    let n = lemma_place(b, a, i);
    assert(b[n] == (Act::Reply { id }));
}

/// The response owed, and what a stream may hold.
pub proof fn lemma_blind_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        frames_in(h, a) == frames_in(h, b),
        l.out == m.out,
    ensures
        owed_reply(h, cfg, a, id) == owed_reply(h, cfg, b, id),
        was_replied(a, id) == was_replied(b, id),
        holds_owed(h, cfg, l, a, id) == holds_owed(h, cfg, m, b, id),
        answered(h, cfg, l, a, id) == answered(h, cfg, m, b, id),
        unspoilt(h, a, id) == unspoilt(h, b, id),
{
    reveal(unspoilt);
    lemma_blind_reads(a, id, Level::Initial);
    lemma_blind_reads(b, id, Level::Initial);
    assert(read_bytes(h, a, id) == read_bytes(h, b, id) && h3_read(a, id) == h3_read(b, id));
    reveal(stream_error);
    if was_replied(a, id) {
        lemma_blind_replied(a, b, id);
    }
    if was_replied(b, id) {
        lemma_blind_replied(b, a, id);
    }
}

pub(crate) proof fn lemma_blind_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        reads_heard(h, l),
    ensures
        reads_heard(h, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(
        h, m.acts.take(i), id, n, fin)) by {
        if let Act::Read { id, n, fin } = m.acts[i] {
            let k = lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[k] == m.acts[i]);
            assert(read_ok(h, l.acts.take(k), id, n, fin));
            lemma_blind_reads(l.acts.take(k), id, Level::Initial);
            lemma_blind_reads(m.acts.take(i), id, Level::Initial);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_replies(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        replies_owed(h, cfg, l),
    ensures
        replies_owed(h, cfg, m),
{
    assert(l.out == m.out) by {
        reveal(same_life);
    }
    assert forall|i: int| 0 <= i < m.acts.len() implies says_owed(h, cfg, m, m.acts.take(i), #[trigger] m.acts[i]) by {
        let x = m.acts[i];
        if x is Reply || x is Sent {
            let k = lemma_same_at(h, cfg, l, m, i);
            let (a, b) = (l.acts.take(k), m.acts.take(i));
            assert(l.acts[k] == x);
            assert(says_owed(h, cfg, l, a, x));
            if let Act::Reply { id } = x {
                lemma_blind_owed(h, cfg, l, m, a, b, id);
            } else if let Act::Sent { ps, .. } = x {
                assert forall|y: int, j: int| 0 <= y < ps.len() && 0 <= j < ps[y].frames.len() implies stream_said(h, cfg, m, b, #[trigger] ps[y].frames[j]) by {
                    assert(stream_said(h, cfg, l, a, ps[y].frames[j]));
                    if let SpecFrame::Stream { stream_id, .. } = ps[y].frames[j] {
                        lemma_blind_owed(h, cfg, l, m, a, b, stream_id);
                    }
                }
            }
        }
    }
}

proof fn lemma_blind_params(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        params_told(h, cfg, l),
    ensures
        params_told(h, cfg, m),
{
    lemma_blind_ends(h, l, m);
    assert(l.tp == m.tp && l.odcid == m.odcid) by {
        reveal(same_life);
    }
    assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
        0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies m.acts[i]->Sent_ps[k].kind is OneRtt || tp_ok(
        h, cfg, m, m.acts[i]->Sent_ps[k].scid) by {
        let n = lemma_same_at(h, cfg, l, m, i);
        assert(l.acts[n]->Sent_ps[k] == m.acts[i]->Sent_ps[k]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_gives(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        crypto_given(h, cfg, l),
    ensures
        crypto_given(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies gives_tls(h, cfg, m, m.acts.take(i), #[trigger] m.acts[i]) by {
        if let Act::Tls { level, data, rand } = m.acts[i] {
            let k = lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[k] == m.acts[i]);
            assert(gives_tls(h, cfg, l, l.acts.take(k), l.acts[k]));
            lemma_blind_reads(l.acts.take(k), 0, level);
            lemma_blind_reads(m.acts.take(i), 0, level);
        }
    }
}

proof fn lemma_blind_speaks(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        crypto_said(h, cfg, l),
    ensures
        crypto_said(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies speaks_tls(h, cfg, m, m.acts.take(i), #[trigger] m.acts[i]) by {
        if m.acts[i] is Sent {
            let k = lemma_same_at(h, cfg, l, m, i);
            assert(speaks_tls(h, cfg, l, l.acts.take(k), l.acts[k]));
        }
    }
}

pub proof fn lemma_blind_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        stays_home(h, l),
    ensures
        stays_home(h, m),
{
    lemma_blind_ends(h, l, m);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, .. } ==> at_home(h, m.acts, ev_peer(h[at]))) by {
        if m.acts[i] is Sent {
            let n = lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            assert(ev_peer(h[born(l)]) == ev_peer(h[born(m)]));
        }
    }
}

/// `accounts_woven` holds of the lives with loss recovery's acts if it does without them.
pub proof fn lemma_blind_accounts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        accounts_woven(h, cfg, ls),
        crate::blind_recv::all_recv_moved(h, cfg, ls, ms),
    ensures
        accounts_woven(h, cfg, ms),
{
    assert(ls.len() == ms.len() && forall|j: int| 0 <= j < ls.len() ==> same_life(#[trigger] ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|j: int| 0 <= j < ms.len() implies life_timed(h, #[trigger] ms[j]) && numbers_rise(h, ms[j]) && credit_kept(h, cfg, ms[j])
        && causes_kept(h, ms[j]) && ids_numbered(h, ms[j]) && close_last(ms[j]) && reads_heard(h, ms[j])
        && replies_owed(h, cfg, ms[j]) && crypto_said(h, cfg, ms[j]) && crypto_given(h, cfg, ms[j])
        && (crate::tp_ids::params_plain(cfg) ==> params_told(h, cfg, ms[j])) by {
        let (l, m) = (ls[j], ms[j]);
        lemma_blind_timed(h, l, m);
        lemma_blind_rise(h, l, m);
        lemma_blind_credit(h, cfg, l, m);
        lemma_blind_caused(h, cfg, l, m);
        lemma_blind_numbered(h, cfg, l, m);
        lemma_blind_close(l, m);
        lemma_blind_heard(h, cfg, l, m);
        lemma_blind_replies(h, cfg, l, m);
        lemma_blind_speaks(h, cfg, l, m);
        lemma_blind_gives(h, cfg, l, m);
        if crate::tp_ids::params_plain(cfg) {
            lemma_blind_params(h, cfg, l, m);
        }
    }
    assert forall|j: int| 0 <= j < ms.len() implies dgrams_wired(h, cfg, #[trigger] ms[j]) by {
        assert(dgrams_wired(h, cfg, ls[j]));
        lemma_blind_wired(h, cfg, ls[j], ms[j]);
    }
    assert forall|j: int| 0 <= j < ms.len() implies room_kept(h, #[trigger] ms[j]) by {
        assert(room_kept(h, ls[j]));
        lemma_blind_room(h, cfg, ls[j], ms[j]);
    }
    assert forall|j: int| 0 <= j < ms.len() implies amp_kept(h, cfg, #[trigger] ms[j]) && echoes_kept(h, ms[j]) && closes_kept(h, ms[j]) by {
        assert(amp_kept(h, cfg, ls[j]) && echoes_kept(h, ls[j]) && closes_kept(h, ls[j]));
        crate::echoes::lemma_blind_echoes(h, cfg, ls[j], ms[j]);
        assert(life_timed(h, ls[j]) && life_timed(h, ms[j]));
        lemma_blind_amp(h, cfg, ls[j], ms[j]);
        crate::heard_again::lemma_blind_closes(h, cfg, ls[j], ms[j]);
    }
    assert forall|j: int, k: int| 0 <= j < k < ms.len() implies ids_apart(h, cfg, #[trigger] ms[j], #[trigger] ms[k]) by {
        assert(ids_apart(h, cfg, ls[j], ls[k]));
        assert(life_timed(h, ls[j]) && life_timed(h, ls[k]) && life_timed(h, ms[j]) && life_timed(h, ms[k]));
        lemma_blind_apart(h, cfg, ls[j], ls[k], ms[j], ms[k]);
    }
    lemma_blind_owned(ls, ms);
    lemma_blind_draws(ls, ms);
    lemma_blind_resets(h, cfg, ls, ms);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies sent_for(h, cfg, ms, at) by {
        lemma_blind_sent(h, cfg, ls, ms, at);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies retry_first(h, cfg, ms, at) by {
        assert(retry_first(h, cfg, ls, at));
        lemma_blind_first(h, cfg, ls, ms, at);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies answered_ok(h, cfg, ms, at) && begun_ok(h, cfg, ms, at) by {
        assert(crate::blind_recv::recv_moved(h, cfg, ls, ms, at)) by {
            reveal(crate::blind_recv::all_recv_moved);
        }
        assert forall|j: int| 0 <= j < ls.len() implies life_timed(h, #[trigger] ls[j]) by {}
        assert forall|j: int| 0 <= j < ms.len() implies life_timed(h, #[trigger] ms[j]) by {}
        crate::blind_recv::lemma_blind_answered(h, cfg, ls, ms, at);
        crate::blind_recv::lemma_blind_begun(h, cfg, ls, ms, at);
    }
}

} // verus!

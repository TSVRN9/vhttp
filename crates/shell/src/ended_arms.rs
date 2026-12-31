//! For `uses_ended`: what had to end a connection stays so as acts are added, and a datagram sent after it carries closes alone
//! (`master::errors_end`). So an end by such a reason is not before a datagram of an open connection. Proved of a packet refused or with a
//! frame that breaks a rule, of a failure of TLS, and of the client's transport parameters, which TLS reports once; `arms_left` names the
//! rest (row asleep-tls-end).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone_tls::lemma_stopped;
use crate::master::*;
use crate::still::{all_within, app_must, lemma_folds_then, packet_must, within};
use crate::theorem::*;
use quic::tp::rfc_transport_params;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::{spec_on_crypto, spec_rank, theorem_event_discipline, SpecServerHs};
use tls::config::SpecCertChain;

verus! {

/// The client's transport parameters have to close the connection.
pub open spec fn params_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    peer_params(tls(h, cfg, l, a).1) matches Some(b) && match rfc_transport_params(b, true) {
        Err(_) => true,
        Ok(t) => t.initial_source_connection_id != Some(first_scid(a)),
    }
}

/// The reasons to end a connection of which it is not proved here that they last as acts are added.
pub open spec fn arms_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    app_must(h, cfg, l, a) || left_behind(h, cfg, l, a) || spent(h, cfg, l, a)
}

/// None of them held at the acts until `s`, nor before.
pub open spec fn unended_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    forall|i: int| 0 <= i <= s ==> !arms_left(h, cfg, l, #[trigger] a.take(i))
}

/// A packet that had to end the connection has to with more acts.
proof fn lemma_packet_on(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
        packet_must(h, cfg, a.take(i)),
    ensures
        packet_must(h, cfg, a),
{
    let b = a.take(i);
    if exists|k: int| 0 <= k < b.len() && (#[trigger] b[k]) is Refused {
        let k = choose|k: int| 0 <= k < b.len() && (#[trigger] b[k]) is Refused;
        assert(a[k] is Refused);
    } else {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, b, n);
        assert(b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1) && b[n] == a[n] && b[0] == a[0]);
        assert(act_ends(h, cfg, a, n));
    }
}

/// A CONNECTION_CLOSE of the client's, or its reset, stays taken in.
proof fn lemma_them_on(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
        closed_by_them(h, a.take(i)),
    ensures
        closed_by_them(h, a),
    decreases a.len(),
{
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_them_on(h, b, i);
        if was_reset(b) {
            let k = choose|k: int| 0 <= k < b.len() && (#[trigger] b[k]) is Reset;
            assert(a[k] is Reset);
        } else {
            let fs = frames_in(h, b);
            let more = frames_in(h, a);
            assert(fs.is_prefix_of(more)) by {
                assert(more =~= fs + more.skip(fs.len() as int));
            }
            lemma_close_on(fs, more);
        }
    }
}

proof fn lemma_close_on(fs: Seq<Fr>, gs: Seq<Fr>)
    requires
        fs.is_prefix_of(gs),
        last_close(fs) is Some,
    ensures
        last_close(gs) is Some,
    decreases gs.len(),
{
    if gs.len() == fs.len() {
        assert(gs =~= fs);
    } else {
        lemma_close_on(fs, gs.drop_last());
    }
}

/// No reason that `must_end` knows holds at the acts before a datagram of an open connection.
proof fn lemma_live_unended(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int)
    requires
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        0 <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
    ensures
        !must_end(h, cfg, z, a.take(s)),
{
    hide(must_end);
    assert(z.acts.take(s) =~= a.take(s));
    assert(z.acts[s] == a[s]);
}

proof fn lemma_within_front(a: Seq<Act>, n: int, k: int)
    requires
        all_within(a, n),
        0 <= k <= a.len(),
    ensures
        all_within(a.take(k), n),
{
    assert forall|i: int| 0 <= i < k implies within(#[trigger] a.take(k)[i], n) by {
        assert(a.take(k)[i] == a[i]);
    }
}

/// A packet that had to end it by the history `g` had to by `h`.
#[verifier::spinoff_prover]
proof fn lemma_packet_ends(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(b, g.len() as int),
        packet_must(g, cfg, b),
    ensures
        must_end(h, cfg, z, b),
{
    if exists|k: int| 0 <= k < b.len() && (#[trigger] b[k]) is Refused {
    } else {
        let n = choose|n: int| #[trigger] act_ends(g, cfg, b, n);
        lemma_within_front(b, g.len() as int, n);
        lemma_within_front(b, g.len() as int, n + 1);
        lemma_folds_then(h, g, cfg, z, b.take(n));
        lemma_folds_then(h, g, cfg, z, b.take(n + 1));
        assert(act_ends(h, cfg, b, n));
    }
}

/// A failure of TLS by the history `g` at or before act `s` is one by `h` at `s`.
#[verifier::spinoff_prover]
proof fn lemma_stop_ends(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(b, g.len() as int),
        0 <= i <= b.len(),
        tls(g, cfg, z, b.take(i)).2 is Some,
    ensures
        must_end(h, cfg, z, b),
{
    lemma_stopped(g, cfg, z, b, i);
    lemma_folds_then(h, g, cfg, z, b);
}

/// A packet refused or one with a frame that breaks a rule, at or before act `s`, is a reason at `s` too: a datagram sent there would carry
/// closes alone.
#[verifier::spinoff_prover]
proof fn lemma_no_packet_before(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        0 <= i <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
    ensures
        !packet_must(g, cfg, a.take(i)),
{
    lemma_live_unended(h, cfg, z, a, s);
    if packet_must(g, cfg, a.take(i)) {
        let b = a.take(s);
        assert(b.take(i) =~= a.take(i));
        lemma_within_front(a, g.len() as int, s);
        lemma_packet_on(g, cfg, b, i);
        lemma_packet_ends(h, g, cfg, z, b);
    }
}

/// The same of a failure of TLS.
#[verifier::spinoff_prover]
proof fn lemma_no_stop_before(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        0 <= i <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
    ensures
        tls(g, cfg, z, a.take(i)).2 is None,
{
    lemma_live_unended(h, cfg, z, a, s);
    if tls(g, cfg, z, a.take(i)).2 is Some {
        let b = a.take(s);
        assert(b.take(i) =~= a.take(i));
        lemma_within_front(a, g.len() as int, s);
        lemma_stop_ends(h, g, cfg, z, b, i);
    }
}

/// Once TLS has reported the client's parameters it is past the ClientHello, which alone brings them.
spec fn params_done(s: SpecServerHs, ev: Seq<SpecTlsEvent>) -> bool {
    peer_params(ev) is Some ==> spec_rank(s.phase) <= 1
}

proof fn lemma_params_more(ev: Seq<SpecTlsEvent>, e: Seq<SpecTlsEvent>)
    requires
        forall|i: int| 0 <= i < e.len() ==> !((#[trigger] e[i]) is PeerParams),
    ensures
        peer_params(ev + e) == peer_params(ev),
    decreases e.len(),
{
    if e.len() == 0 {
        assert(ev + e =~= ev);
    } else {
        let f = e.drop_last();
        assert((ev + e).drop_last() =~= ev + f);
        assert((ev + e).last() == e[e.len() - 1]);
        lemma_params_more(ev, f);
    }
}

/// One step of TLS: parameters that it has already are kept, and none comes after them.
#[verifier::spinoff_prover]
proof fn lemma_params_step(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, ev: Seq<SpecTlsEvent>, level: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        params_done(s, ev),
    ensures
        ({
            let (n, r) = spec_on_crypto(cfg, tp, s, level, data, rand);
            let v = match r {
                Ok(e) => ev + e,
                Err(_) => ev,
            };
            &&& params_done(n, v)
            &&& peer_params(ev) is Some ==> peer_params(v) == peer_params(ev)
        }),
{
    hide(spec_on_crypto);
    theorem_event_discipline(cfg, tp, s, level, data, rand);
    let (n, r) = spec_on_crypto(cfg, tp, s, level, data, rand);
    if let Ok(e) = r {
        if exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]) is PeerParams {
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]) is PeerParams;
            assert((s.phase is Start || s.phase is HrrSent) && n.phase is WaitFinished);
        } else {
            lemma_params_more(ev, e);
        }
    }
}

/// The parameters that TLS has by act `i` it has by each later one.
proof fn lemma_params_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
    ensures
        params_done(tls(h, cfg, l, a).0, tls(h, cfg, l, a).1),
        peer_params(tls(h, cfg, l, a.take(i)).1) is Some ==> peer_params(tls(h, cfg, l, a).1) == peer_params(tls(h, cfg, l, a.take(i)).1),
    decreases a.len(),
{
    hide(spec_on_crypto);
    if i == a.len() {
        assert(a.take(i) =~= a);
    }
    if a.len() > 0 {
        let b = a.drop_last();
        let k = if i < a.len() { i } else { 0 };
        assert(b.take(k) =~= a.take(k));
        lemma_params_kept(h, cfg, l, b, k);
        let (s, ev, stop) = tls(h, cfg, l, b);
        if let Act::Tls { level, data, rand } = a.last() {
            if stop is None {
                lemma_params_step(cfg.chains, l.tp, s, ev, level, data, tls_rand(h, rand));
            }
        }
    }
}

/// The same of the client's transport parameters.
#[verifier::spinoff_prover]
proof fn lemma_no_params_before(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        0 <= i <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
    ensures
        !params_end(g, cfg, z, a.take(i)),
{
    hide(tls);
    lemma_live_unended(h, cfg, z, a, s);
    if params_end(g, cfg, z, a.take(i)) {
        let b = a.take(s);
        assert(b.take(i) =~= a.take(i));
        assert(i > 0) by {
            assert(a.take(0) =~= Seq::<Act>::empty());
            reveal_with_fuel(tls, 1);
        }
        assert(first_scid(a.take(i)) == first_scid(b)) by {
            assert(a.take(i)[0] == b[0]);
        }
        lemma_params_kept(g, cfg, z, b, i);
        lemma_within_front(a, g.len() as int, s);
        lemma_folds_then(h, g, cfg, z, b);
        assert(must_end(h, cfg, z, b));
    }
}

/// So nothing had ended it by act `s`, if none of `arms_left` had.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unended(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        closed_by_us(g, a) is None,
        !closed_by_them(g, a),
        0 <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
        unended_left(g, cfg, z, a, s),
    ensures
        crate::uses_ended::unended_upto(g, cfg, z, a, s),
{
    assert forall|i: int| 0 <= i <= s implies !ending(g, cfg, z, #[trigger] a.take(i)) by {
        let b = a.take(i);
        assert(!arms_left(g, cfg, z, b));
        if closed_by_us(g, b) is Some {
            crate::gone_wake::lemma_closed_stays(g, a, i, a.len() as int);
            assert(a.take(a.len() as int) =~= a);
        }
        if closed_by_them(g, b) {
            lemma_them_on(g, a, i);
        }
        if must_close(g, cfg, z, b) {
            lemma_no_packet_before(h, g, cfg, z, a, s, i);
            lemma_no_stop_before(h, g, cfg, z, a, s, i);
            lemma_no_params_before(h, g, cfg, z, a, s, i);
            crate::still::lemma_must_split(g, cfg, z, b);
        }
    }
}

} // verus!

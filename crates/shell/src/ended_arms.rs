//! For `uses_ended`: what had to end a connection stays so as acts are added, and a datagram sent after it carries closes alone
//! (`master::errors_end`). So an end by such a reason is not before a datagram of an open connection. Proved of a packet refused or with a
//! frame that breaks a rule, of a failure of TLS, of the client's transport parameters, which TLS reports once, of CRYPTO data left
//! behind (what would take it away fails TLS), and of all that is HTTP/3's (`ended_h3`). `arms_left` names the rest (row asleep-tls-end).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ended_h3::{lemma_app_front, reads_fine};
use crate::gone_tls::lemma_stopped;
use crate::heard_fold::{lemma_once_step, once};
use h3::api_spec::h3_refused::rfc_h3_close;
use quic::payload::PacketKind;
use tls::handshake::rfc_next_message;
use crate::master::*;
use crate::still::{all_within, app_must, hs_must, lemma_folds_then, lemma_heeded_then, packet_must, within};
use crate::theorem::*;
use quic::tp::rfc_transport_params;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::{
    spec_drain, spec_expected, spec_on_crypto, spec_rank, spec_reader, spec_secrets_of, spec_step, spec_with_reader, theorem_event_discipline,
    SpecServerHs,
};
use tls::config::SpecCertChain;

verus! {

/// The client's transport parameters have to close the connection.
pub open spec fn params_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    peer_params(tls(h, cfg, l, a).1) matches Some(b) && match rfc_transport_params(b, true) {
        Err(_) => true,
        Ok(t) => t.initial_source_connection_id != Some(first_scid(a)),
    }
}

/// The reasons to end a connection of which it is not proved here that they last as acts are added (carryover asleep-tls-end).
pub open spec fn arms_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    spent(h, cfg, l, a)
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
pub(crate) proof fn lemma_them_on(h: Seq<Ev>, a: Seq<Act>, i: int)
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

/// Framing and stepping the messages of one level leaves what is buffered of another as it was.
proof fn lemma_drain_other(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, rand: Seq<u8>, acc: Seq<SpecTlsEvent>, lv: Level)
    requires
        level != lv,
    ensures
        spec_reader(spec_drain(cfg, tp, s, level, rand, acc).0, lv) == spec_reader(s, lv),
    decreases spec_rank(s.phase),
{
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, buf.take(n as int), rand) {
                    assert(spec_reader(s2, lv) == spec_reader(s, lv) && spec_rank(s2.phase) < spec_rank(s.phase));
                    lemma_drain_other(cfg, tp, s2, level, rand, acc + evs, lv);
                }
            }
        }
    }
}

/// A call that TLS takes, once it has left level `lv`: no byte for that level, what is buffered of it stays, and a complete handshake stays
/// complete.
#[verifier::spinoff_prover]
proof fn lemma_left_call(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, data: Seq<u8>, rand: Seq<u8>, lv: Level)
    requires
        !(spec_expected(s.phase) matches Some((l, _)) && l == lv),
        spec_on_crypto(cfg, tp, s, level, data, rand).1 is Ok,
    ensures
        level == lv ==> data.len() == 0,
        spec_reader(spec_on_crypto(cfg, tp, s, level, data, rand).0, lv) == spec_reader(s, lv),
        s.phase is Complete ==> spec_on_crypto(cfg, tp, s, level, data, rand).0.phase is Complete,
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        assert(s.phase is Complete ==> spec_expected(s0.phase) is None);
        if level != lv {
            lemma_drain_other(cfg, tp, s0, level, rand, seq![], lv);
        } else {
            assert(spec_reader(s, level) + data =~= spec_reader(s, level));
            assert(s0 =~= s);
        }
    }
}

/// TLS holds or was to get bytes of a level that it has left, or it has failed: the first or the second is so with one more act.
#[verifier::spinoff_prover]
proof fn lemma_behind_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        left_behind(h, cfg, l, a),
        once(tls(h, cfg, l, a).0, tls(h, cfg, l, a).1),
    ensures
        left_behind(h, cfg, l, a.push(x)) || tls(h, cfg, l, a.push(x)).2 is Some,
{
    hide(spec_on_crypto);
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert(b.last() == x);
    let (s, ev, stop) = tls(h, cfg, l, a);
    if tls(h, cfg, l, b).2 is None {
        let lv = if level_over(h, cfg, l, a, Level::Initial) && (s.initial.len() > 0 || crypto_past(
            h,
            a,
            PacketKind::Initial,
            tls_fed(a, Level::Initial),
        )) {
            Level::Initial
        } else {
            Level::Handshake
        };
        assert(level_over(h, cfg, l, a, lv));
        let k = kind_at(lv);
        assert(!(spec_expected(s.phase) matches Some((w, _)) && w == lv)) by {
            if lv is Initial {
                lemma_secrets_at(ev, Level::Handshake);
            }
        }
        assert(stop is None);
        let s2 = tls(h, cfg, l, b).0;
        if let Act::Tls { level, data, rand } = x {
            lemma_left_call(cfg.chains, l.tp, s, level, data, tls_rand(h, rand), lv);
            let r = spec_on_crypto(cfg.chains, l.tp, s, level, data, tls_rand(h, rand));
            let e = r.1->Ok_0;
            assert(tls(h, cfg, l, b) == (r.0, ev + e, None::<u64>));
            lemma_secrets_on(ev, e, Level::Handshake);
        }
        assert(tls_fed(b, lv) == tls_fed(a, lv));
        assert(spec_reader(s2, lv) == spec_reader(s, lv));
        assert(level_over(h, cfg, l, b, lv));
        if crypto_past(h, a, k, tls_fed(a, lv)) {
            lemma_past_on(h, a, x, k, tls_fed(a, lv));
        }
        assert(spec_reader(s2, lv).len() > 0 || crypto_past(h, b, k, tls_fed(b, lv)));
    }
}

proof fn lemma_secrets_at(ev: Seq<SpecTlsEvent>, lv: Level)
    requires
        secrets(ev, lv) is Some,
    ensures
        exists|i: int| 0 <= i < ev.len() && spec_secrets_of(#[trigger] ev[i]) is Some,
    decreases ev.len(),
{
    if ev.last() matches SpecTlsEvent::Secrets { level, .. } && level == lv {
        assert(spec_secrets_of(ev[ev.len() - 1]) is Some);
    } else {
        lemma_secrets_at(ev.drop_last(), lv);
        let i = choose|i: int| 0 <= i < ev.drop_last().len() && spec_secrets_of(#[trigger] ev.drop_last()[i]) is Some;
        assert(ev[i] == ev.drop_last()[i]);
    }
}

proof fn lemma_secrets_on(ev: Seq<SpecTlsEvent>, e: Seq<SpecTlsEvent>, lv: Level)
    ensures
        secrets(ev, lv) is Some ==> secrets(ev + e, lv) is Some,
    decreases e.len(),
{
    if e.len() == 0 {
        assert(ev + e =~= ev);
    } else {
        lemma_secrets_on(ev, e.drop_last(), lv);
        assert((ev + e).drop_last() =~= ev + e.drop_last());
    }
}

/// CRYPTO data that was received stays received.
proof fn lemma_past_on(h: Seq<Ev>, a: Seq<Act>, x: Act, k: PacketKind, n: nat)
    requires
        crypto_past(h, a, k, n),
    ensures
        crypto_past(h, a.push(x), k, n),
{
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    let fs = frames_in(h, a);
    let gs = frames_in(h, b);
    assert(fs.is_prefix_of(gs)) by {
        assert(gs =~= fs + gs.skip(fs.len() as int));
    }
    lemma_chunks_on(fs, gs, k);
    let xs = crypto_chunks(fs, k);
    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1.len() > 0 && xs[i].0 + xs[i].1.len() > n;
    assert(crypto_chunks(gs, k)[i] == xs[i]);
}

proof fn lemma_chunks_on(fs: Seq<Fr>, gs: Seq<Fr>, k: PacketKind)
    requires
        fs.is_prefix_of(gs),
    ensures
        crypto_chunks(fs, k).is_prefix_of(crypto_chunks(gs, k)),
    decreases gs.len(),
{
    if gs.len() == fs.len() {
        assert(gs =~= fs);
    } else {
        lemma_chunks_on(fs, gs.drop_last(), k);
    }
}

/// The same with one more act of any kind.
#[verifier::spinoff_prover]
proof fn lemma_behind_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, x: Act)
    requires
        left_behind(h, cfg, l, b) || tls(h, cfg, l, b).2 is Some,
    ensures
        left_behind(h, cfg, l, b.push(x)) || tls(h, cfg, l, b.push(x)).2 is Some,
{
    hide(tls);
    hide(left_behind);
    let a = b.push(x);
    if tls(h, cfg, l, b).2 is Some {
        assert(b =~= a.take(b.len() as int));
        lemma_stopped(h, cfg, l, a, b.len() as int);
    } else {
        lemma_tls_once(h, cfg, l, b);
        lemma_behind_push(h, cfg, l, b, x);
    }
}

/// The same with all the acts that came after.
#[verifier::spinoff_prover]
proof fn lemma_behind_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
        left_behind(h, cfg, l, a.take(i)) || tls(h, cfg, l, a.take(i)).2 is Some,
    ensures
        left_behind(h, cfg, l, a) || tls(h, cfg, l, a).2 is Some,
    decreases a.len(),
{
    hide(tls);
    hide(left_behind);
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_behind_on(h, cfg, l, b, i);
        assert(b.push(a.last()) =~= a);
        lemma_behind_one(h, cfg, l, b, a.last());
    }
}

/// TLS gives the secrets of a level once, and past the ClientHello.
proof fn lemma_tls_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        once(tls(h, cfg, l, a).0, tls(h, cfg, l, a).1),
    decreases a.len(),
{
    hide(spec_on_crypto);
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_tls_once(h, cfg, l, b);
        let (s, ev, stop) = tls(h, cfg, l, b);
        if let Act::Tls { level, data, rand } = a.last() {
            if stop is None {
                lemma_once_step(cfg.chains, l.tp, s, ev, level, data, tls_rand(h, rand));
            }
        }
    }
}

/// The same of CRYPTO data left behind.
#[verifier::spinoff_prover]
proof fn lemma_no_behind_before(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        0 <= i <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
    ensures
        !left_behind(g, cfg, z, a.take(i)),
{
    hide(tls);
    lemma_live_unended(h, cfg, z, a, s);
    if left_behind(g, cfg, z, a.take(i)) {
        let b = a.take(s);
        assert(b.take(i) =~= a.take(i));
        lemma_behind_on(g, cfg, z, b, i);
        lemma_within_front(a, g.len() as int, s);
        lemma_folds_then(h, g, cfg, z, b);
        assert(left_behind(h, cfg, z, b) || tls(h, cfg, z, b).2 is Some) by {
            assert(forall|k: PacketKind, n: nat| #[trigger] crypto_past(h, b, k, n) == crypto_past(g, b, k, n));
        }
        assert(must_end(h, cfg, z, b));
    }
}

/// The two histories say the same of what HTTP/3 has read by acts of the shorter.
#[verifier::spinoff_prover]
proof fn lemma_seen_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(b, g.len() as int),
    ensures
        frames_in(g, b) == frames_in(h, b),
        frames_out(g, b) == frames_out(h, b),
        h3_seen(g, z, b) == h3_seen(h, z, b),
        forall|id: u64| #[trigger] read_bytes(g, b, id) == read_bytes(h, b, id),
        forall|id: u64| #[trigger] request_ends(g, z, b, id) == request_ends(h, z, b, id),
{
    hide(frames_in);
    hide(frames_out);
    lemma_folds_then(h, g, cfg, z, b);
    assert forall|id: u64| #[trigger] read_bytes(g, b, id) == read_bytes(h, b, id) by {}
    let (s, t) = (h3_seen(g, z, b), h3_seen(h, z, b));
    assert(s.req =~= t.req);
    assert(s.uni =~= t.uni);
    assert(s == t);
    assert forall|id: u64| #[trigger] request_ends(g, z, b, id) == request_ends(h, z, b, id) by {
        lemma_heeded_then(h, g, cfg, z, b, id);
    }
}

/// A unidirectional stream's error, by acts that both histories say the same of.
proof fn lemma_uni_then(h: Seq<Ev>, g: Seq<Ev>, z: Life, b: Seq<Act>)
    requires
        h3_seen(g, z, b) == h3_seen(h, z, b),
        uni_ends(g, z, b),
    ensures
        uni_ends(h, z, b),
{
    let (id, c) = choose|id: u64, c: u64| id % 4 == 2 && h3_read(b, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(g, z, b), id, h3_read(b, id).1, c);
    assert(rfc_h3_close(h3_seen(h, z, b), id, h3_read(b, id).1, c));
}

/// The same of a request stream's.
proof fn lemma_req_then(h: Seq<Ev>, g: Seq<Ev>, z: Life, b: Seq<Act>)
    requires
        h3_seen(g, z, b) == h3_seen(h, z, b),
        forall|id: u64| #[trigger] request_ends(g, z, b, id) == request_ends(h, z, b, id),
        req_ends(g, z, b),
    ensures
        req_ends(h, z, b),
{
    let (id, c) = choose|id: u64, c: u64| id % 4 == 0 && h3_read(b, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(g, z, b), id, h3_read(b, id).1, c)
        && request_ends(g, z, b, id);
    assert(rfc_h3_close(h3_seen(h, z, b), id, h3_read(b, id).1, c));
    assert(request_ends(h, z, b, id));
}

/// A reason of HTTP/3's by the history `g` is one by `h`.
#[verifier::spinoff_prover]
proof fn lemma_app_ends_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(b, g.len() as int),
        uni_ends(g, z, b) || req_ends(g, z, b) || critical_ends(g, b),
    ensures
        must_end(h, cfg, z, b),
{
    lemma_seen_then(h, g, cfg, z, b);
    if uni_ends(g, z, b) {
        lemma_uni_then(h, g, z, b);
    } else if req_ends(g, z, b) {
        lemma_req_then(h, g, z, b);
    } else {
        assert(critical_ends(h, b));
    }
}

/// HTTP/3 read as `master::reads_heard` says, by the acts before one of the life's.
proof fn lemma_reads_fine(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(b, g.len() as int),
        b.is_prefix_of(z.acts),
        reads_heard(h, z),
    ensures
        reads_fine(g, b),
{
    assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]) matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(g, b.take(k), id, n, fin)) by {
        assert(z.acts[k] == b[k]);
        assert(z.acts.take(k) =~= b.take(k));
        lemma_within_front(b, g.len() as int, k);
        lemma_folds_then(h, g, cfg, z, b.take(k));
    }
}

/// The same of HTTP/3's reasons.
#[verifier::spinoff_prover]
proof fn lemma_no_app_before(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        errors_end(h, cfg, z),
        reads_heard(h, z),
        0 <= i <= s < a.len(),
        a[s] is Sent && live_act(a[s]),
    ensures
        !app_must(g, cfg, z, a.take(i)),
{
    lemma_live_unended(h, cfg, z, a, s);
    if app_must(g, cfg, z, a.take(i)) {
        let b = a.take(s);
        assert(b.take(i) =~= a.take(i));
        lemma_within_front(a, g.len() as int, s);
        lemma_reads_fine(h, g, cfg, z, b);
        lemma_app_front(g, cfg, z, b, i);
        lemma_app_ends_then(h, g, cfg, z, b);
    }
}

/// What had to close the connection by the first acts has to by all of them, where HTTP/3 read the bytes the server was given.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_must_on(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, i: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        reads_heard(h, z),
        0 <= i <= a.len(),
        must_close(g, cfg, z, a.take(i)),
    ensures
        must_close(g, cfg, z, a),
{
    let b = a.take(i);
    crate::still::lemma_must_split(g, cfg, z, b);
    if packet_must(g, cfg, b) {
        lemma_packet_on(g, cfg, a, i);
        crate::still::lemma_must_join(g, cfg, z, a);
    } else if app_must(g, cfg, z, b) {
        lemma_reads_fine(h, g, cfg, z, a);
        lemma_app_front(g, cfg, z, a, i);
        assert(must_end(g, cfg, z, a));
    } else {
        lemma_hs_on(g, cfg, z, a, i);
    }
}

/// The same of the handshake's reasons.
#[verifier::spinoff_prover]
proof fn lemma_hs_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
        hs_must(h, cfg, l, a.take(i)),
    ensures
        must_close(h, cfg, l, a),
{
    let b = a.take(i);
    if tls(h, cfg, l, b).2 is Some || left_behind(h, cfg, l, b) {
        lemma_behind_on(h, cfg, l, a, i);
        assert(must_end(h, cfg, l, a));
    } else {
        assert(i > 0) by {
            assert(a.take(0) =~= Seq::<Act>::empty());
            reveal_with_fuel(tls, 1);
        }
        assert(first_scid(b) == first_scid(a)) by {
            assert(b[0] == a[0]);
        }
        lemma_params_kept(h, cfg, l, a, i);
        assert(must_end(h, cfg, l, a));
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
        reads_heard(h, z),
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
            lemma_no_behind_before(h, g, cfg, z, a, s, i);
            lemma_no_app_before(h, g, cfg, z, a, s, i);
            crate::still::lemma_must_split(g, cfg, z, b);
        }
    }
}

} // verus!

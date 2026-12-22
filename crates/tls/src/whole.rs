//! The handshake over whole streams. `on_crypto` takes the client's CRYPTO bytes as they arrive; `hs_whole` is the same
//! state machine over all of them at once, and `theorem_hs_whole_step` says the pieces do not matter: after any calls the
//! state is `hs_whole`'s, and the events returned so far, in order, are its events. So what the server sent, the secrets
//! it gave and what it knows of the client are a function of the client's bytes, our configuration and one draw.
use crate::codes::*;
use crate::config::*;
use crate::flight::*;
use crate::handshake::*;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::schedule::zeros32;
use crate::server::*;
use vstd::prelude::*;

verus! {

/// TLS before the client's first byte.
pub open spec fn hs_start() -> SpecServerHs {
    SpecServerHs {
        phase: SpecPhase::Start,
        initial: seq![],
        handshake: seq![],
        transcript: seq![],
        ch1: None,
        ch1_exts: seq![],
        client_vd: zeros32(),
        err: 0,
    }
}

/// The server's handshake on the client's whole CRYPTO streams: `ci` at Initial, then `ch` at Handshake. `rand` is the draw
/// of the call that answers the ClientHello.
pub open spec fn hs_whole(cfg: Seq<SpecCertChain>, tp: Seq<u8>, ci: Seq<u8>, ch: Seq<u8>, rand: Seq<u8>) -> (
    SpecServerHs,
    Result<Seq<SpecTlsEvent>, u64>,
) {
    let a = spec_drain(cfg, tp, spec_with_reader(hs_start(), Level::Initial, ci), Level::Initial, rand, seq![]);
    match a.1 {
        Err(e) => a,
        Ok(evs) => spec_drain(cfg, tp, spec_with_reader(a.0, Level::Handshake, ch), Level::Handshake, rand, evs),
    }
}

/// `s` is TLS's state, not failed, after the streams `ci` and `ch`, and `evs` every event it has returned.
pub open spec fn hs_ran(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    ci: Seq<u8>,
    ch: Seq<u8>,
    rand: Seq<u8>,
    evs: Seq<SpecTlsEvent>,
) -> bool {
    &&& hs_whole(cfg, tp, ci, ch, rand) == (s, Ok::<Seq<SpecTlsEvent>, u64>(evs))
    // Nothing is read at Handshake before the ServerHello.
    &&& spec_rank(s.phase) >= 2 ==> ch.len() == 0
}

/// A step takes the message, not the readers.
proof fn lemma_step_reader(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, x: Seq<u8>, m: Seq<u8>, rand: Seq<u8>)
    ensures
        spec_step(cfg, tp, spec_with_reader(s, l, x), m, rand) == match spec_step(cfg, tp, s, m, rand) {
            Err(e) => Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
            Ok((s2, evs)) => Ok((spec_with_reader(s2, l, x), evs)),
        },
{
    hide(crate::client_hello::rfc_client_hello);
    hide(crate::negotiate::rfc_negotiate);
    hide(crate::schedule::spec_message_hash);
    hide(crate::server_msgs::spec_hello_retry_request_bytes);
}

/// A step that leaves the ClientHello unanswered drew nothing.
proof fn lemma_step_rand(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, r0: Seq<u8>, r1: Seq<u8>)
    requires
        spec_step(cfg, tp, s, m, r0) matches Ok((s2, _)) && spec_rank(s2.phase) >= 2,
    ensures
        spec_step(cfg, tp, s, m, r1) == spec_step(cfg, tp, s, m, r0),
{
    hide(crate::client_hello::rfc_client_hello);
    hide(crate::negotiate::rfc_negotiate);
    hide(crate::schedule::spec_message_hash);
    hide(crate::server_msgs::spec_hello_retry_request_bytes);
}

/// A drain keeps the other level's reader, never fails without an alert, and never raises the rank.
proof fn lemma_drain_facts(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, rand: Seq<u8>, acc: Seq<SpecTlsEvent>)
    ensures
        ({
            let (n, r) = spec_drain(cfg, tp, s, l, rand, acc);
            &&& spec_rank(n.phase) <= spec_rank(s.phase)
            &&& l is Initial ==> n.handshake == s.handshake
            &&& r is Ok && !(s.phase is Failed) ==> !(n.phase is Failed)
            &&& r is Err ==> n.phase is Failed
        }),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((k, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, l);
        if k == l {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, l, buf.skip(n as int));
                lemma_step_facts(cfg, tp, s1, buf.take(n as int), rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, buf.take(n as int), rand) {
                    lemma_drain_facts(cfg, tp, s2, l, rand, acc + evs);
                }
            }
        }
    }
}

/// A drain that leaves the ClientHello unanswered drew nothing.
proof fn lemma_drain_rand(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, r0: Seq<u8>, r1: Seq<u8>, acc: Seq<SpecTlsEvent>)
    requires
        spec_drain(cfg, tp, s, l, r0, acc).1 is Ok,
        spec_rank(spec_drain(cfg, tp, s, l, r0, acc).0.phase) >= 2,
    ensures
        spec_drain(cfg, tp, s, l, r1, acc) == spec_drain(cfg, tp, s, l, r0, acc),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((k, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, l);
        if k == l {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, l, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, r0);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, r0) {
                    lemma_drain_facts(cfg, tp, s2, l, r0, acc + evs);
                    lemma_step_rand(cfg, tp, s1, m, r0, r1);
                    lemma_drain_rand(cfg, tp, s2, l, r0, r1, acc + evs);
                }
            }
        }
    }
}

/// The events drained before come first.
proof fn lemma_drain_acc(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, rand: Seq<u8>, x: Seq<SpecTlsEvent>, y: Seq<SpecTlsEvent>)
    ensures
        spec_drain(cfg, tp, s, l, rand, x + y) == (spec_drain(cfg, tp, s, l, rand, y).0, match spec_drain(cfg, tp, s, l, rand, y).1 {
            Ok(e) => Ok(x + e),
            Err(e) => Err(e),
        }),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((k, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, l);
        if k == l {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, l, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    assert(x + y + evs =~= x + (y + evs));
                    lemma_drain_acc(cfg, tp, s2, l, rand, x, y + evs);
                }
            }
        }
    }
}

/// Draining, then `d` more bytes and draining on, is draining with `d` there from the start.
proof fn lemma_drain_more(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, rand: Seq<u8>, acc: Seq<SpecTlsEvent>, d: Seq<u8>)
    requires
        !(l is OneRtt),
        spec_drain(cfg, tp, s, l, rand, acc).1 is Ok,
    ensures
        ({
            let (n, r) = spec_drain(cfg, tp, s, l, rand, acc);
            spec_drain(cfg, tp, spec_with_reader(s, l, spec_reader(s, l) + d), l, rand, acc) == spec_drain(
                cfg,
                tp,
                spec_with_reader(n, l, spec_reader(n, l) + d),
                l,
                rand,
                r->Ok_0,
            )
        }),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((k, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, l);
        if k == l {
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let m = buf.take(n as int);
                let rest = buf.skip(n as int);
                let s1 = spec_with_reader(s, l, rest);
                let t = spec_with_reader(s, l, buf + d);
                let t1 = spec_with_reader(s, l, rest + d);
                theorem_next_message_extend(buf, d, ty);
                assert((buf + d).take(n as int) =~= m);
                assert((buf + d).skip(n as int) =~= rest + d);
                assert(spec_reader(t, l) == buf + d);
                assert(spec_with_reader(t, l, rest + d) == t1);
                assert(spec_with_reader(s1, l, rest + d) == t1);
                lemma_step_facts(cfg, tp, s1, m, rand);
                lemma_step_reader(cfg, tp, s1, l, rest + d, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    assert(spec_reader(s2, l) == rest);
                    lemma_drain_more(cfg, tp, s2, l, rand, acc + evs, d);
                }
            }
        }
    }
}

/// A refused call leaves TLS failed.
pub proof fn theorem_err_failed(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand).1 is Err ==> spec_on_crypto(cfg, tp, s, level, data, rand).0.phase
            is Failed,
{
    lemma_drain_facts(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data), level, rand, seq![]);
}

/// Before the first byte.
pub proof fn lemma_hs_whole_none(cfg: Seq<SpecCertChain>, tp: Seq<u8>, rand: Seq<u8>)
    ensures
        hs_ran(cfg, tp, hs_start(), seq![], seq![], rand, seq![]),
{
    let s = hs_start();
    assert(spec_with_reader(s, Level::Initial, seq![]) == s);
    assert(spec_with_reader(s, Level::Handshake, seq![]) == s);
    lemma_drain_none(cfg, tp, s, Level::Initial, HT_CLIENT_HELLO, rand, seq![]);
    lemma_drain_off(cfg, tp, s, Level::Handshake, rand, seq![]);
}

/// The draw that answers the ClientHello: this call's until one has.
pub open spec fn hs_draw(s: SpecServerHs, r0: Seq<u8>, r: Seq<u8>) -> Seq<u8> {
    if spec_rank(s.phase) >= 2 {
        r
    } else {
        r0
    }
}

/// One `on_crypto` call that does not fail is the whole handshake with `data` at the end of its level's stream, and its
/// events are the ones that follow.
pub proof fn theorem_hs_whole_step(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    ci: Seq<u8>,
    ch: Seq<u8>,
    r0: Seq<u8>,
    e0: Seq<SpecTlsEvent>,
    level: Level,
    data: Seq<u8>,
    r: Seq<u8>,
)
    requires
        hs_ran(cfg, tp, s, ci, ch, r0, e0),
        data.len() > 0,
        spec_on_crypto(cfg, tp, s, level, data, r).1 is Ok,
    ensures
        ({
            let (n, evs) = spec_on_crypto(cfg, tp, s, level, data, r);
            hs_ran(
                cfg,
                tp,
                n,
                if level is Initial { ci + data } else { ci },
                if level is Initial { ch } else { ch + data },
                hs_draw(s, r0, r),
                e0 + evs->Ok_0,
            )
        }),
{
    hide(spec_step);
    hide(spec_drain);
    let q = hs_draw(s, r0, r);
    let e = Seq::<SpecTlsEvent>::empty();
    let i0 = spec_with_reader(hs_start(), Level::Initial, ci);
    let a = spec_drain(cfg, tp, i0, Level::Initial, r0, seq![]);
    let ea = a.1->Ok_0;
    let a1 = spec_with_reader(a.0, Level::Handshake, ch);
    lemma_drain_facts(cfg, tp, i0, Level::Initial, r0, seq![]);
    lemma_drain_facts(cfg, tp, a1, Level::Handshake, r0, ea);
    assert(e0 + e =~= e0);
    if level is Initial {
        // The ClientHello is unanswered: the Handshake drain did nothing.
        assert(spec_rank(s.phase) >= 2 && ch =~= seq![]);
        lemma_drain_off(cfg, tp, a1, Level::Handshake, r0, ea);
        assert(a1 == s && ea == e0);
        assert(a.0 == s);
        lemma_drain_rand(cfg, tp, i0, Level::Initial, r0, r, seq![]);
        lemma_drain_more(cfg, tp, i0, Level::Initial, r, seq![], data);
        assert(spec_with_reader(i0, Level::Initial, ci + data) == spec_with_reader(hs_start(), Level::Initial, ci + data));
        let s1 = spec_with_reader(s, Level::Initial, s.initial + data);
        lemma_drain_acc(cfg, tp, s1, Level::Initial, r, e0, e);
        lemma_drain_facts(cfg, tp, s1, Level::Initial, r, e);
        let (n, evs) = spec_drain(cfg, tp, s1, Level::Initial, r, e);
        assert(spec_with_reader(n, Level::Handshake, ch) == n);
        if n.phase is WaitFinished {
            lemma_drain_none(cfg, tp, n, Level::Handshake, HT_FINISHED, r, e0 + evs->Ok_0);
        } else {
            lemma_drain_off(cfg, tp, n, Level::Handshake, r, e0 + evs->Ok_0);
        }
    } else {
        assert(level is Handshake && s.phase is WaitFinished);
        lemma_drain_more(cfg, tp, a1, Level::Handshake, r0, ea, data);
        assert(spec_with_reader(a1, Level::Handshake, ch + data) == spec_with_reader(a.0, Level::Handshake, ch + data));
        let s1 = spec_with_reader(s, Level::Handshake, s.handshake + data);
        lemma_drain_acc(cfg, tp, s1, Level::Handshake, r0, e0, e);
        lemma_drain_facts(cfg, tp, s1, Level::Handshake, r0, e);
        lemma_finish_rand(cfg, tp, s1, r0, r);
    }
}

/// Nothing is drawn once the ClientHello is answered.
proof fn lemma_finish_rand(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, r0: Seq<u8>, r1: Seq<u8>)
    requires
        s.phase is WaitFinished,
    ensures
        spec_drain(cfg, tp, s, Level::Handshake, r1, seq![]) == spec_drain(cfg, tp, s, Level::Handshake, r0, seq![]),
{
    let buf = s.handshake;
    if let Ok(Some(n)) = rfc_next_message(buf, HT_FINISHED) {
        let s1 = spec_with_reader(s, Level::Handshake, buf.skip(n as int));
        let m = buf.take(n as int);
        assert(spec_step(cfg, tp, s1, m, r0) == spec_step(cfg, tp, s1, m, r1));
        lemma_step_facts(cfg, tp, s1, m, r0);
        if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, r0) {
            assert(s2.phase is Complete);
            lemma_drain_off(cfg, tp, s2, Level::Handshake, r0, seq![] + evs);
            lemma_drain_off(cfg, tp, s2, Level::Handshake, r1, seq![] + evs);
        }
    }
}

} // verus!

//! The client's transport parameters while its ClientHello arrives: `hs_held` is what a
//! handshake state holds of the extension, its bytes so far and its declared length, and `theorem_tp_held` says a call
//! only appends to them, by no more than the bytes it was given, up to the bytes `PeerParams` hands over. So a caller
//! that reads `TlsApi::tp_held` after each call can parse the parameters as they arrive.
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::ch_raw::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::config::SpecCertChain;
#[allow(unused_imports)]
use crate::flight::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::hs_exec::*;
#[allow(unused_imports)]
use crate::schedule::*;
#[allow(unused_imports)]
use crate::server::*;
#[allow(unused_imports)]
use crate::server_msgs::*;
use vstd::prelude::*;

verus! {

/// The first transport parameters extension's bytes so far and its length, once its header is read.
pub open spec fn rw_held(w: RwS) -> Option<(Seq<u8>, nat)> {
    match w.tp {
        Some(t) => Some((t, t.len())),
        None => if w.e.hv.k >= 4 && w.e.hv.n as u16 == EXT_QUIC_TRANSPORT_PARAMETERS {
            Some((w.cur.skip(4), w.e.lv.n))
        } else {
            None
        },
    }
}

/// `rw_held` of a ClientHello body's bytes so far (the machine's configuration does not matter, `lemma_run_tab`).
pub open spec fn ch_held(body: Seq<u8>) -> Option<(Seq<u8>, nat)> {
    rw_held(ch_run(tab_of(Seq::empty()), ch_init(None), body).xb.w)
}

/// What the handshake holds of the parameters it will hand over: the ClientHello's so far, or ClientHello1's, which
/// ClientHello2 must repeat (RFC 8446 §4.1.2).
pub open spec fn hs_held(s: SpecServerHs) -> Option<(Seq<u8>, nat)> {
    match s.phase {
        SpecPhase::Start => ch_held(body_of(s.initial)),
        SpecPhase::HrrSent => Some((s.ch1->Some_0.transport_params, s.ch1->Some_0.transport_params.len())),
        _ => None,
    }
}

/// `b` is `a` with at most `d` more bytes.
pub open spec fn held_ext(a: Option<(Seq<u8>, nat)>, b: Option<(Seq<u8>, nat)>, d: nat) -> bool {
    match a {
        None => b matches Some((y, _)) ==> y.len() <= d,
        Some((x, n)) => b matches Some((y, m)) && m == n && x.len() <= y.len() <= x.len() + d && y.take(x.len() as int)
            == x,
    }
}

proof fn lemma_ext_trans(a: Option<(Seq<u8>, nat)>, b: Option<(Seq<u8>, nat)>, c: Option<(Seq<u8>, nat)>, d: nat, e: nat)
    requires
        held_ext(a, b, d),
        held_ext(b, c, e),
    ensures
        held_ext(a, c, d + e),
{
    if let (Some((x, _)), Some((y, _)), Some((z, _))) = (a, b, c) {
        assert(z.take(x.len() as int) =~= y.take(x.len() as int));
    }
}

/// The entry cursor counts the current entry's bytes.
spec fn rw_cnt(w: RwS) -> bool {
    &&& w.cur.len() == w.e.hv.k
    &&& w.e.hv.k < 2 ==> w.e.lv == vc_init()
    &&& w.e.hv.k >= 2 ==> w.e.lv.k + 2 == w.e.hv.k
    &&& w.e.hv.k >= 4 ==> w.cur.len() < 4 + w.e.lv.n
    &&& w.tp matches Some(t) ==> t.len() <= 0xffff
    &&& w.e.lv.k == 0 ==> w.e.lv.n == 0
    &&& w.e.lv.k == 1 ==> w.e.lv.n < 0x100
    &&& w.e.lv.n <= 0xffff
}

proof fn lemma_rw_held_step(w: RwS, b: u8)
    requires
        rw_cnt(w),
    ensures
        rw_cnt(rw_step(w, b)),
        held_ext(rw_held(w), rw_held(rw_step(w, b)), 1),
{
    let w2 = rw_step(w, b);
    let cur = w.cur.push(b);
    if w.e.hv.k >= 4 {
        assert(cur.skip(4) =~= w.cur.skip(4).push(b));
        assert(cur.skip(4).take(w.cur.skip(4).len() as int) =~= w.cur.skip(4));
    } else if w.e.hv.k == 3 {
        assert(cur.skip(4) =~= Seq::<u8>::empty());
    }
    if let Some(t) = w.tp {
        assert(t.take(t.len() as int) =~= t);
    }
}

/// `rw_cnt` along a ClientHello.
proof fn lemma_ch_held_step(cfg: CfgTable, s: ChS, b: u8)
    requires
        rw_cnt(s.xb.w),
    ensures
        rw_cnt(ch_step(cfg, s, b).xb.w),
        held_ext(rw_held(s.xb.w), rw_held(ch_step(cfg, s, b).xb.w), 1),
{
    lemma_rw_held_step(s.xb.w, b);
    if let Some((x, _)) = rw_held(s.xb.w) {
        assert(x.take(x.len() as int) =~= x);
    }
}

proof fn lemma_ch_cnt(cfg: CfgTable, q: Seq<u8>)
    ensures
        rw_cnt(ch_run(cfg, ch_init(None), q).xb.w),
    decreases q.len(),
{
    hide(ch_step);
    if q.len() > 0 {
        lemma_ch_cnt(cfg, q.drop_last());
        lemma_ch_held_step(cfg, ch_run(cfg, ch_init(None), q.drop_last()), q.last());
    }
}

/// `a`'s parameters are the start of those of `a + b`.
proof fn lemma_ch_held_cat(a: Seq<u8>, b: Seq<u8>)
    ensures
        held_ext(ch_held(a), ch_held(a + b), b.len()),
    decreases b.len(),
{
    hide(ch_step);
    let cfg = tab_of(Seq::empty());
    if b.len() == 0 {
        assert(a + b =~= a);
        if let Some((x, _)) = ch_held(a) {
            assert(x.take(x.len() as int) =~= x);
        }
    } else {
        let q = a + b.drop_last();
        lemma_ch_held_cat(a, b.drop_last());
        lemma_ch_cnt(cfg, q);
        lemma_ch_held_step(cfg, ch_run(cfg, ch_init(None), q), b.last());
        assert((a + b).drop_last() =~= q);
        lemma_ext_trans(ch_held(a), ch_held(q), ch_held(a + b), (b.len() - 1) as nat, 1);
    }
}

/// The bytes held never pass the declared length, itself at most 0xffff.
pub proof fn lemma_ch_held_len(body: Seq<u8>)
    ensures
        ch_held(body) matches Some((x, n)) ==> x.len() <= n <= 0xffff,
{
    lemma_ch_cnt(tab_of(Seq::empty()), body);
}

/// Two states that differ in the extension machine's typed bodies at most.
spec fn same_but_l(a: ChS, b: ChS) -> bool {
    b == (ChS { xb: XbS { l: b.xb.l, ..a.xb }, ..a })
}

/// The machine's configuration reaches the typed bodies only.
pub proof fn lemma_run_tab(c1: CfgTable, c2: CfgTable, q: Seq<u8>)
    ensures
        ch_run(c1, ch_init(None), q).xb.w == ch_run(c2, ch_init(None), q).xb.w,
{
    lemma_run_tab_l(c1, c2, q);
}

proof fn lemma_run_tab_l(c1: CfgTable, c2: CfgTable, q: Seq<u8>)
    ensures
        same_but_l(ch_run(c1, ch_init(None), q), ch_run(c2, ch_init(None), q)),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_run_tab_l(c1, c2, q.drop_last());
    }
}

/// An accepted ClientHello holds its parameters whole, and so does any longer run of bytes that starts with it.
pub proof fn lemma_held_ok(body: Seq<u8>)
    requires
        rfc_client_hello(body) is Ok,
    ensures
        ch_held(body) == Some((rfc_client_hello(body)->Ok_0.transport_params, rfc_client_hello(body)->Ok_0.transport_params.len())),
{
    lemma_ch_ok_raw(tab_of(Seq::empty()), None, body);
}

/// The message `m` at the front of `r + data`: what `r` held, `m`'s ClientHello hands over whole.
proof fn lemma_held_msg(r: Seq<u8>, data: Seq<u8>, n: int)
    requires
        4 <= n <= (r + data).len(),
        rfc_client_hello((r + data).take(n).skip(4)) is Ok,
    ensures
        ({
            let v = rfc_client_hello((r + data).take(n).skip(4))->Ok_0.transport_params;
            held_ext(ch_held(body_of(r)), Some((v, v.len())), data.len())
        }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    let m = (r + data).take(n);
    let b = m.skip(4);
    lemma_held_ok(b);
    if n <= r.len() {
        // the reader already held the whole message: later bytes change nothing
        let rest = r.skip(n);
        assert(body_of(r) =~= b + rest);
        lemma_ch_held_cat(b, rest);
        lemma_ch_held_len(body_of(r));
        let v = rfc_client_hello(b)->Ok_0.transport_params;
        let y = ch_held(body_of(r))->Some_0.0;
        assert(y.take(v.len() as int) =~= y);
        assert(v.take(v.len() as int) =~= v);
    } else {
        let more = b.skip(body_of(r).len() as int);
        assert(b =~= body_of(r) + more);
        lemma_ch_held_cat(body_of(r), more);
    }
}

/// `body_of` of a longer reader.
proof fn lemma_held_open(r: Seq<u8>, data: Seq<u8>)
    ensures
        held_ext(ch_held(body_of(r)), ch_held(body_of(r + data)), data.len()),
{
    let more = body_of(r + data).skip(body_of(r).len() as int);
    assert(body_of(r + data) =~= body_of(r) + more);
    lemma_ch_held_cat(body_of(r), more);
}

/// Every `PeerParams` of `evs` is what `h` held with at most `d` more bytes.
pub open spec fn params_ext(h: Option<(Seq<u8>, nat)>, evs: Seq<SpecTlsEvent>, d: nat) -> bool {
    forall|i: int| 0 <= i < evs.len() && (#[trigger] evs[i]) is PeerParams ==> held_ext(
        h,
        Some((evs[i]->PeerParams_0, evs[i]->PeerParams_0.len())),
        d,
    )
}

/// ClientHello2's parameters are ClientHello1's (`spec_ch2_same`), and a HelloRetryRequest keeps ClientHello1's.
proof fn lemma_step_ch1(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, _)) ==> {
            &&& s2.phase is HrrSent ==> s.phase is Start && rfc_client_hello(m.skip(4)) is Ok && s2.ch1 == Some(
                rfc_client_hello(m.skip(4))->Ok_0,
            )
            &&& s.phase is HrrSent && s2.phase is WaitFinished ==> rfc_client_hello(m.skip(4)) is Ok
                && s.ch1->Some_0.transport_params == rfc_client_hello(m.skip(4))->Ok_0.transport_params
        },
{
    hide(rfc_client_hello);
    hide(crate::negotiate::rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    hide(spec_ch_exts);
}

/// The drain from a state after ClientHello1: nothing more is held.
proof fn lemma_drain_hrr(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, rand: Seq<u8>, acc: Seq<SpecTlsEvent>)
    requires
        !(s.phase is Start),
        params_ext(hs_held(s), acc, 0) || !(s.phase is HrrSent),
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) matches (s2, r) ==> {
            &&& s2.phase is HrrSent ==> s.phase is HrrSent && hs_held(s2) == hs_held(s)
            &&& !(s2.phase is Start)
            &&& s.phase is HrrSent ==> (r matches Ok(evs) ==> params_ext(hs_held(s), evs, 0))
            &&& !(s.phase is HrrSent) ==> (r matches Ok(evs) ==> evs == acc || (evs == acc.push(SpecTlsEvent::Complete)))
        },
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                lemma_step_ch1(cfg, tp, s1, m, rand);
                theorem_peer_params(cfg, tp, s1, m, rand);
                lemma_step_events(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    // Finished is next at Handshake, nothing after it: the drain at this level stops
                    if s.phase is HrrSent {
                        let c = s.ch1->Some_0.transport_params;
                        assert(c.take(c.len() as int) =~= c);
                        assert(s2.phase is WaitFinished);
                        lemma_drain_off(cfg, tp, s2, level, rand, acc + evs);
                    } else {
                        assert(acc + evs =~= acc.push(SpecTlsEvent::Complete));
                        lemma_drain_off(cfg, tp, s2, level, rand, acc + evs);
                    }
                }
            }
        }
    }
}

/// `TlsApi::tp_held`'s law over a call: what is held after it, and what it hands over, extend what was held by at most
/// the bytes it was given.
pub proof fn theorem_tp_held(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, level: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        ({
            let (s2, r) = spec_on_crypto(cfg, tp, s, level, data, rand);
            &&& s.phase is Start || s.phase is HrrSent ==> {
                &&& s2.phase is Start || s2.phase is HrrSent ==> held_ext(hs_held(s), hs_held(s2), data.len())
                &&& r matches Ok(evs) ==> params_ext(hs_held(s), evs, data.len())
            }
            &&& !(s.phase is Start || s.phase is HrrSent) ==> !(s2.phase is Start || s2.phase is HrrSent)
        }),
{
    hide(spec_step);
    hide(spec_drain);
    let none = Seq::<SpecTlsEvent>::empty();
    if let Some((x, _)) = hs_held(s) {
        assert(x.take(x.len() as int) =~= x);
    }
    if s.phase is Failed || (data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level)) {
    } else {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        if !(s.phase is Start) {
            assert(hs_held(s0) == hs_held(s));
            lemma_drain_hrr(cfg, tp, s0, level, rand, none);
            if let (_, Ok(evs)) = spec_drain(cfg, tp, s0, level, rand, none) {
                assert(s.phase is HrrSent ==> params_ext(hs_held(s), evs, data.len()));
            }
        } else if level is Initial {
            lemma_start(cfg, tp, s, data, rand);
        } else {
            lemma_drain_off(cfg, tp, s0, level, rand, none);
            assert(s0.initial == s.initial);
        }
    }
}

/// A new handshake holds no parameters.
pub proof fn lemma_held_start(s: SpecServerHs)
    requires
        s.phase is Start,
        s.initial.len() == 0,
    ensures
        hs_held(s) is None,
{
}

/// `theorem_tp_held` from `Start`, at Initial.
proof fn lemma_start(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, data: Seq<u8>, rand: Seq<u8>)
    requires
        s.phase is Start,
    ensures
        ({
            let s0 = spec_with_reader(s, Level::Initial, s.initial + data);
            let (s2, r) = spec_drain(cfg, tp, s0, Level::Initial, rand, Seq::empty());
            &&& s2.phase is Start || s2.phase is HrrSent ==> held_ext(hs_held(s), hs_held(s2), data.len())
            &&& r matches Ok(evs) ==> params_ext(hs_held(s), evs, data.len())
        }),
{
    hide(spec_step);
    hide(rfc_client_hello);
    let l = Level::Initial;
    let none = Seq::<SpecTlsEvent>::empty();
    let s0 = spec_with_reader(s, l, s.initial + data);
    let buf = s.initial + data;
    lemma_held_open(s.initial, data);
    if let Ok(Some(n)) = rfc_next_message(buf, HT_CLIENT_HELLO) {
        let s1 = spec_with_reader(s0, l, buf.skip(n as int));
        let m = buf.take(n as int);
        lemma_step_facts(cfg, tp, s1, m, rand);
        lemma_step_ch1(cfg, tp, s1, m, rand);
        theorem_peer_params(cfg, tp, s1, m, rand);
        if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
            assert(none + evs =~= evs);
            if rfc_client_hello(m.skip(4)) is Ok {
                lemma_held_msg(s.initial, data, n as int);
            }
            if s2.phase is HrrSent {
                lemma_step_hrr(cfg, tp, s1, m, rand);
                lemma_drain_hrr(cfg, tp, s2, l, rand, evs);
                if let (_, Ok(all)) = spec_drain(cfg, tp, s2, l, rand, evs) {
                    assert forall|i: int| 0 <= i < all.len() && (#[trigger] all[i]) is PeerParams implies held_ext(
                        hs_held(s),
                        Some((all[i]->PeerParams_0, all[i]->PeerParams_0.len())),
                        data.len(),
                    ) by {
                        lemma_ext_trans(hs_held(s), hs_held(s2), Some((all[i]->PeerParams_0, all[i]->PeerParams_0.len())), data.len(), 0);
                    }
                }
            } else {
                lemma_drain_off(cfg, tp, s2, l, rand, evs);
            }
        }
    }
}

/// A HelloRetryRequest step hands over no parameters.
proof fn lemma_step_hrr(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> s2.phase is HrrSent ==> forall|i: int|
            0 <= i < evs.len() ==> !((#[trigger] evs[i]) is PeerParams),
{
    hide(spec_step);
    theorem_peer_params(cfg, tp, s, m, rand);
}

} // verus!

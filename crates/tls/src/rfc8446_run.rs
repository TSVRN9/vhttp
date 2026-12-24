//! `rfc8446_server` over any run of `spec_on_crypto`: for a statement that folds the handshake over a history of calls (the
//! master theorem's `tls`), with no server to take `TlsApi::lemma_wf` of.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api::*;
use crate::api_spec::*;
#[cfg(verus_keep_ghost)]
use crate::client_hello::rfc_ch_fields;
#[allow(unused_imports)]
use crate::config::SpecCertChain;
#[allow(unused_imports)]
use crate::codes::*;
use crate::flight::*;
#[allow(unused_imports)]
use crate::rfc8446::*;
#[allow(unused_imports)]
use crate::rfc8446_inv::*;
#[allow(unused_imports)]
use crate::send_bound::*;
#[allow(unused_imports)]
use crate::server::*;

verus! {

/// One call: `data`, the next CRYPTO bytes of `level`, with the random bytes `rand`.
pub struct SpecTlsFeed {
    pub level: Level,
    pub data: Seq<u8>,
    pub rand: Seq<u8>,
}

/// The view after the calls `fs`, in order, from `v`.
pub open spec fn tls_run(v: SpecTls, fs: Seq<SpecTlsFeed>) -> SpecTls
    decreases fs.len(),
{
    if fs.len() == 0 {
        v
    } else {
        let f = fs.last();
        tls_next(tls_run(v, fs.drop_last()), f.level, f.data, f.rand)
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# Whenever an implementation encounters a fatal error condition, it
//# SHOULD send an appropriate fatal alert and MUST close the connection
//# without sending or receiving any additional data.
/// How many of the calls `fs` TLS heard: those up to its first alert, that one included; all of them without one.
pub open spec fn tls_heard(v: SpecTls, fs: Seq<SpecTlsFeed>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else if tls_run(v, fs.drop_last()).wire.out is Alert {
        tls_heard(v, fs.drop_last())
    } else {
        fs.len()
    }
}

/// The bytes the calls `fs` hand over at `level`.
pub open spec fn fed_at(fs: Seq<SpecTlsFeed>, level: Level) -> Seq<u8>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        fed_at(fs.drop_last(), level) + if fs.last().level == level {
            fs.last().data
        } else {
            Seq::empty()
        }
    }
}

/// TLS came from `o` to `v` by reading CRYPTO bytes alone, each call with the random bytes `rand`: its configuration and
/// parameters are `o`'s, and its record holds every call (`theorem_run_rfc8446`).
#[verifier::opaque]
pub open spec fn tls_fed_by(o: SpecTls, v: SpecTls, rand: Seq<u8>) -> bool {
    exists|fs: Seq<SpecTlsFeed>| #[trigger] tls_run(o, fs) == v && forall|i: int|
        0 <= i < fs.len() ==> (#[trigger] fs[i]).rand == rand
}

/// No call.
pub proof fn lemma_fed_none(v: SpecTls, rand: Seq<u8>)
    ensures
        tls_fed_by(v, v, rand),
{
    reveal(tls_fed_by);
    assert(tls_run(v, Seq::<SpecTlsFeed>::empty()) == v);
}

/// One call.
pub proof fn lemma_fed_one(v: SpecTls, level: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        tls_fed_by(v, tls_next(v, level, data, rand), rand),
{
    reveal(tls_fed_by);
    let e = Seq::<SpecTlsFeed>::empty();
    let fs = e.push(SpecTlsFeed { level, data, rand });
    assert(fs.drop_last() =~= e);
    assert(tls_run(v, e) == v);
    assert(tls_run(v, fs) == tls_next(v, level, data, rand));
}

/// A run of `a` then `b` is the run of `b` from where `a` ends.
pub proof fn lemma_run_add(v: SpecTls, a: Seq<SpecTlsFeed>, b: Seq<SpecTlsFeed>)
    ensures
        tls_run(v, a + b) == tls_run(tls_run(v, a), b),
    decreases b.len(),
{
    hide(tls_next);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_run_add(v, a, b.drop_last());
    }
}

/// `tls_fed_by` composes, and keeps the configuration and the parameters.
pub proof fn lemma_fed_trans(a: SpecTls, b: SpecTls, c: SpecTls, rand: Seq<u8>)
    requires
        tls_fed_by(a, b, rand),
        tls_fed_by(b, c, rand),
    ensures
        tls_fed_by(a, c, rand),
{
    reveal(tls_fed_by);
    let f = choose|f: Seq<SpecTlsFeed>| #[trigger] tls_run(a, f) == b && forall|i: int|
        0 <= i < f.len() ==> (#[trigger] f[i]).rand == rand;
    let g = choose|g: Seq<SpecTlsFeed>| #[trigger] tls_run(b, g) == c && forall|i: int|
        0 <= i < g.len() ==> (#[trigger] g[i]).rand == rand;
    lemma_run_add(a, f, g);
    assert forall|i: int| 0 <= i < (f + g).len() implies (#[trigger] (f + g)[i]).rand == rand by {
        if i < f.len() {
            assert((f + g)[i] == f[i]);
        } else {
            assert((f + g)[i] == g[i - f.len()]);
        }
    }
}

/// What a run keeps.
pub proof fn lemma_fed_same(o: SpecTls, v: SpecTls, rand: Seq<u8>)
    requires
        tls_fed_by(o, v, rand),
    ensures
        v.cfg == o.cfg,
        v.tp == o.tp,
{
    reveal(tls_fed_by);
    let f = choose|f: Seq<SpecTlsFeed>| #[trigger] tls_run(o, f) == v && forall|i: int|
        0 <= i < f.len() ==> (#[trigger] f[i]).rand == rand;
    lemma_run_same(o, f);
}

proof fn lemma_run_same(v: SpecTls, fs: Seq<SpecTlsFeed>)
    ensures
        tls_run(v, fs).cfg == v.cfg,
        tls_run(v, fs).tp == v.tp,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_run_same(v, fs.drop_last());
    }
}

/// Clause C over a run: whatever the calls, the bytes received, the bytes sent and the secrets are RFC 8446's.
pub proof fn theorem_run_rfc8446(v: SpecTls, fs: Seq<SpecTlsFeed>)
    requires
        tls_start(v, v.cfg, v.tp),
        send_cfg_ok(v.cfg, v.tp),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).rand.len() == TLS_RAND_LEN,
    ensures
        rfc8446_server(v.cfg, v.tp, tls_run(v, fs).wire),
        // The record's received bytes are those handed over, until an alert ends it.
        // The record holds the bytes of the calls up to the alert, that one's included, and of every call without one.
        tls_heard(v, fs) <= fs.len(),
        tls_run(v, fs).wire.rx_i == fed_at(fs.take(tls_heard(v, fs) as int), Level::Initial),
        tls_run(v, fs).wire.rx_h == fed_at(fs.take(tls_heard(v, fs) as int), Level::Handshake),
        tls_run(v, fs).wire.rx_1 == fed_at(fs.take(tls_heard(v, fs) as int), Level::OneRtt),
        !(tls_run(v, fs).wire.out is Alert) ==> {
            &&& tls_run(v, fs).wire.rx_i == fed_at(fs, Level::Initial)
            &&& tls_run(v, fs).wire.rx_h == fed_at(fs, Level::Handshake)
            &&& tls_run(v, fs).wire.rx_1 == fed_at(fs, Level::OneRtt)
        },
{
    lemma_run_inv(v, fs);
    assert(fs.take(fs.len() as int) =~= fs);
    let r = tls_run(v, fs);
    lemma_wire_rfc(v.cfg, v.tp, r.hs, r.wire);
}

/// The events leave the received bytes alone, and none undoes an alert.
proof fn lemma_events_rx(w: SpecHsWire, evs: Seq<SpecTlsEvent>)
    ensures
        ({
            let w2 = wire_events(w, evs);
            &&& w2.rx_i == w.rx_i
            &&& w2.rx_h == w.rx_h
            &&& w2.rx_1 == w.rx_1
            &&& !(w.out is Alert) ==> !(w2.out is Alert)
        }),
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_events_rx(w, evs.drop_last());
    }
}

/// One call: until an alert ends it, the record gains the bytes handed over at their level and nothing else received.
pub proof fn lemma_next_rx(v: SpecTls, level: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        !(v.wire.out is Alert),
    ensures
        ({
            let w = tls_next(v, level, data, rand).wire;
            &&& w.rx_i == if level is Initial { v.wire.rx_i + data } else { v.wire.rx_i }
            &&& w.rx_h == if level is Handshake { v.wire.rx_h + data } else { v.wire.rx_h }
            &&& w.rx_1 == if level is OneRtt { v.wire.rx_1 + data } else { v.wire.rx_1 }
            &&& w.out is Alert <==> spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand).1 is Err
        }),
{
    if let Ok(evs) = spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand).1 {
        lemma_events_rx(wire_rx(v.wire, level, data, rand), evs);
    }
}

/// The secrets `evs` gives are those on the record after it, unless it is `bad`; those given before stay.
proof fn lemma_events_secrets(w: SpecHsWire, evs: Seq<SpecTlsEvent>)
    ensures
        ({
            let w2 = wire_events(w, evs);
            !w2.bad ==> {
                &&& !w.bad
                &&& w.hs is Some ==> w2.hs == w.hs
                &&& w.ap is Some ==> w2.ap == w.ap
                &&& forall|k: int| 0 <= k < evs.len() ==> #[trigger] secrets_on(w2, evs[k])
            }
        }),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let p = evs.drop_last();
        lemma_events_secrets(w, p);
        let w2 = wire_events(w, evs);
        if !w2.bad {
            assert forall|k: int| 0 <= k < evs.len() implies #[trigger] secrets_on(w2, evs[k]) by {
                if k < p.len() {
                    assert(p[k] == evs[k]);
                    assert(secrets_on(wire_events(w, p), p[k]));
                }
            }
        }
    }
}

/// If `e` gives secrets, they are a level's above Initial and stand on the record `w`.
pub open spec fn secrets_on(w: SpecHsWire, e: SpecTlsEvent) -> bool {
    e matches SpecTlsEvent::Secrets { level, client, server } ==> match level {
        Level::Initial => false,
        Level::Handshake => w.hs == Some((client, server)),
        Level::OneRtt => w.ap == Some((client, server)),
    }
}

/// `secrets_on` of every event of a call.
#[verifier::opaque]
pub open spec fn secrets_all(w: SpecHsWire, evs: Seq<SpecTlsEvent>) -> bool {
    forall|k: int| 0 <= k < evs.len() ==> #[trigger] secrets_on(w, evs[k])
}

/// One call: the secrets it gives are those on the record, and those given before stay.
pub proof fn lemma_next_secrets(v: SpecTls, level: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        !tls_next(v, level, data, rand).wire.bad,
    ensures
        ({
            let w = tls_next(v, level, data, rand).wire;
            &&& v.wire.hs is Some ==> w.hs == v.wire.hs
            &&& v.wire.ap is Some ==> w.ap == v.wire.ap
            &&& !(v.wire.out is Alert) ==> (spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand).1 matches Ok(evs)
                ==> secrets_all(w, evs))
        }),
{
    if let Ok(evs) = spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand).1 {
        if !(v.wire.out is Alert) {
            reveal(secrets_all);
            lemma_events_secrets(wire_rx(v.wire, level, data, rand), evs);
        }
    }
}

/// The code a handshake ends with is an alert's (0x0100 to 0x01ff) or one of the QUIC codes RFC 9000 gives (0x0a, 0x0d):
/// a QUIC error code as it stands.
#[verifier::spinoff_prover]
pub proof fn lemma_alert_code(cfg: Seq<SpecCertChain>, tp: Seq<u8>, w: SpecHsWire)
    requires
        rfc8446_server(cfg, tp, w),
    ensures
        w.out matches SpecHsOut::Alert(e) ==> e <= 0x1ff,
{
    hide(rfc_ch_fields);
    reveal(rfc8446_server);
    reveal(rfc_flight_refused);
}

/// The client's transport parameters `evs` gives are those on the record `w`.
#[verifier::opaque]
pub open spec fn params_all(w: SpecHsWire, evs: Seq<SpecTlsEvent>) -> bool {
    forall|k: int| 0 <= k < evs.len() ==> ((#[trigger] evs[k]) matches SpecTlsEvent::PeerParams(p) ==> w.peer_tp == Some(p))
}

/// The parameters given before stay, and those `evs` gives stand on the record, unless it is `bad`.
proof fn lemma_events_params(w: SpecHsWire, evs: Seq<SpecTlsEvent>)
    ensures
        ({
            let w2 = wire_events(w, evs);
            !w2.bad ==> {
                &&& !w.bad
                &&& w.peer_tp is Some ==> w2.peer_tp == w.peer_tp
                &&& params_all(w2, evs)
            }
        }),
    decreases evs.len(),
{
    reveal(params_all);
    if evs.len() > 0 {
        let p = evs.drop_last();
        lemma_events_params(w, p);
        let w2 = wire_events(w, evs);
        if !w2.bad {
            assert forall|k: int| 0 <= k < evs.len() implies ((#[trigger] evs[k]) matches SpecTlsEvent::PeerParams(q) ==> w2.peer_tp
                == Some(q)) by {
                if k < p.len() {
                    assert(p[k] == evs[k]);
                }
            }
        }
    }
}

/// One call: the client's transport parameters it gives are those on the record, and those given before stay.
pub proof fn lemma_next_params(v: SpecTls, level: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        !tls_next(v, level, data, rand).wire.bad,
    ensures
        ({
            let w = tls_next(v, level, data, rand).wire;
            &&& v.wire.peer_tp is Some ==> w.peer_tp == v.wire.peer_tp
            &&& !(v.wire.out is Alert) ==> (spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand).1 matches Ok(evs)
                ==> params_all(w, evs))
        }),
{
    if let Ok(evs) = spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand).1 {
        if !(v.wire.out is Alert) {
            lemma_events_params(wire_rx(v.wire, level, data, rand), evs);
        }
    }
}

/// The client's transport parameters the events `evs` gave: the last given.
pub open spec fn params_in(evs: Seq<SpecTlsEvent>) -> Option<Seq<u8>>
    decreases evs.len(),
{
    if evs.len() == 0 {
        None
    } else {
        match evs.last() {
            SpecTlsEvent::PeerParams(p) => Some(p),
            _ => params_in(evs.drop_last()),
        }
    }
}

/// Events after others.
pub proof fn lemma_params_cat(a: Seq<SpecTlsEvent>, b: Seq<SpecTlsEvent>)
    ensures
        params_in(a + b) == if params_in(b) is Some { params_in(b) } else { params_in(a) },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_params_cat(a, b.drop_last());
    }
}

/// The record takes the parameters the events give, and keeps its own if they give none.
pub proof fn lemma_wire_params(w: SpecHsWire, evs: Seq<SpecTlsEvent>)
    ensures
        wire_events(w, evs).peer_tp == if params_in(evs) is Some { params_in(evs) } else { w.peer_tp },
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_wire_params(w, evs.drop_last());
    }
}

proof fn lemma_run_inv(v: SpecTls, fs: Seq<SpecTlsFeed>)
    requires
        tls_start(v, v.cfg, v.tp),
        send_cfg_ok(v.cfg, v.tp),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).rand.len() == TLS_RAND_LEN,
    ensures
        ({
            let r = tls_run(v, fs);
            &&& r.cfg == v.cfg
            &&& r.tp == v.tp
            &&& wire_inv(v.cfg, v.tp, r.hs, r.wire)
            &&& tls_heard(v, fs) <= fs.len()
            &&& !(r.wire.out is Alert) ==> tls_heard(v, fs) == fs.len()
            &&& r.wire.rx_i == fed_at(fs.take(tls_heard(v, fs) as int), Level::Initial)
            &&& r.wire.rx_h == fed_at(fs.take(tls_heard(v, fs) as int), Level::Handshake)
            &&& r.wire.rx_1 == fed_at(fs.take(tls_heard(v, fs) as int), Level::OneRtt)
        }),
    decreases fs.len(),
{
    hide(spec_on_crypto);
    hide(wire_inv);
    hide(send_cfg_ok);
    if fs.len() == 0 {
        lemma_wire_start(v.cfg, v.tp, v.hs);
        assert(fs.take(0) =~= fs);
        assert(v.wire.rx_i =~= fed_at(fs, Level::Initial));
        assert(v.wire.rx_h =~= fed_at(fs, Level::Handshake));
        assert(v.wire.rx_1 =~= fed_at(fs, Level::OneRtt));
    } else {
        let gs = fs.drop_last();
        let f = fs.last();
        assert forall|i: int| 0 <= i < gs.len() implies (#[trigger] gs[i]).rand.len() == TLS_RAND_LEN by {
            assert(gs[i] == fs[i]);
        }
        lemma_run_inv(v, gs);
        let q = tls_run(v, gs);
        let n = tls_heard(v, gs) as int;
        assert(gs.take(n) =~= fs.take(n));
        assert(gs.take(gs.len() as int) =~= gs);
        assert(fs.take(fs.len() as int) =~= fs);
        theorem_wire_step(v.cfg, v.tp, q.hs, q.wire, f.level, f.data, f.rand);
        let w1 = wire_rx(q.wire, f.level, f.data, f.rand);
        if let Ok(evs) = spec_on_crypto(q.cfg, q.tp, q.hs, f.level, f.data, f.rand).1 {
            lemma_events_rx(w1, evs);
        }
        let none = Seq::<u8>::empty();
        assert(q.wire.rx_i + none =~= q.wire.rx_i);
        assert(q.wire.rx_h + none =~= q.wire.rx_h);
        assert(q.wire.rx_1 + none =~= q.wire.rx_1);
    }
}

} // verus!

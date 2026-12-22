//! `rfc8446_server` over any run of `spec_on_crypto`: for a statement that folds the handshake over a history of calls (the
//! master theorem's `tls`), with no server to take `TlsApi::lemma_wf` of.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api::*;
#[allow(unused_imports)]
use crate::api_spec::*;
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

/// Clause C over a run: whatever the calls, the bytes received, the bytes sent and the secrets are RFC 8446's.
pub proof fn theorem_run_rfc8446(v: SpecTls, fs: Seq<SpecTlsFeed>)
    requires
        tls_start(v, v.cfg, v.tp),
        send_cfg_ok(v.cfg, v.tp),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).rand.len() == TLS_RAND_LEN,
    ensures
        rfc8446_server(v.cfg, v.tp, tls_run(v, fs).wire),
        // The record's received bytes are those handed over, until an alert ends it.
        !(tls_run(v, fs).wire.out is Alert) ==> {
            &&& tls_run(v, fs).wire.rx_i == fed_at(fs, Level::Initial)
            &&& tls_run(v, fs).wire.rx_h == fed_at(fs, Level::Handshake)
            &&& tls_run(v, fs).wire.rx_1 == fed_at(fs, Level::OneRtt)
        },
{
    lemma_run_inv(v, fs);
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
        }),
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_events_rx(w, evs.drop_last());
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
            &&& !(r.wire.out is Alert) ==> {
                &&& r.wire.rx_i == fed_at(fs, Level::Initial)
                &&& r.wire.rx_h == fed_at(fs, Level::Handshake)
                &&& r.wire.rx_1 == fed_at(fs, Level::OneRtt)
            }
        }),
    decreases fs.len(),
{
    hide(spec_on_crypto);
    hide(wire_inv);
    hide(send_cfg_ok);
    if fs.len() == 0 {
        lemma_wire_start(v.cfg, v.tp, v.hs);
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

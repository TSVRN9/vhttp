//! TLS with the client's transport parameters parsed as their ClientHello arrives.
//! `TlsTp` is a `TlsApi` and the parser of the bytes `TlsApi::tp_held` shows: after every call the parser has read
//! exactly those (`tp_held::theorem_tp_held`: a call appends at most the bytes it was given), so when `PeerParams`
//! comes only that call's bytes are left, and `got` holds `rfc_transport_params` of the whole value for `on_params`.
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[allow(unused_imports)]
use quic::codes::TRANSPORT_PARAMETER_ERROR;
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use quic::tp::{allowed_tp_err, rfc_transport_params, tp_cids_ok, tp_mem_max};
use quic::tp_exec::*;
#[allow(unused_imports)]
use tls::api::*;
#[allow(unused_imports)]
use tls::api_spec::*;
use tls::codes::TlsRand;
use tls::flight::{Level, TlsEvent};
#[cfg(verus_keep_ghost)]
use tls::hs_exec::EV_CAP;
#[allow(unused_imports)]
use tls::server::*;
#[cfg(verus_keep_ghost)]
use tls::tp_held::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// `TlsTp::on_crypto`'s charge: TLS's, the parameters' bytes the call brought, a parser made and finished, and the
/// look through the call's events.
pub open spec fn x_tls_tp(d: nat) -> nat {
    x_tls_on_crypto(d) + x_tp_feed(d) + c_tp_new() + c_tp_end() + 0x20
}

/// The handshake may still receive a ClientHello.
pub open spec fn tp_open(s: SpecServerHs) -> bool {
    s.phase is Start || s.phase is HrrSent
}

/// `r` is the parse of the parameters `v`, refused only as RFC 9000 lets a server refuse them.
pub open spec fn tp_parsed(r: Result<TransportParams, u64>, v: Seq<u8>) -> bool {
    match r {
        Ok(t) => rfc_transport_params(v, true) == Ok::<quic::tp::SpecTp, u64>(t@),
        Err(e) => e == TRANSPORT_PARAMETER_ERROR && allowed_tp_err(v) && rfc_transport_params(v, true) == Err::<
            quic::tp::SpecTp,
            u64,
        >(e),
    }
}

/// The parser `p` has read what `h` holds.
pub open spec fn tp_synced(h: Option<(Seq<u8>, nat)>, p: Option<TpParser>) -> bool {
    match h {
        None => p is None,
        Some((x, n)) => p matches Some(q) && q.wf() && q.fed() == x && q.total() == n,
    }
}

/// Only a handshake that may still receive a ClientHello holds parameters.
proof fn lemma_held_open(s: SpecServerHs)
    ensures
        hs_held(s) is Some ==> tp_open(s),
{
}

pub struct TlsTp<T> {
    pub tls: T,
    /// The parameters' parser, from their extension's header to `PeerParams`.
    pub p: Option<TpParser>,
    /// The parameters, once `PeerParams` came.
    pub got: Option<Result<TransportParams, u64>>,
}

impl<'a, T: TlsApi<'a>> TlsTp<T> {
    pub open spec fn view(&self) -> SpecTls {
        self.tls.view()
    }

    /// Closed: the glue carries it and reads none of it (unfolded, it cost `transmit_run` and `pump_backlog` 1M rlimit).
    pub closed spec fn wf(&self) -> bool {
        &&& self.tls.wf()
        &&& self.p matches Some(q) ==> q.wf()
        &&& self.got matches Some(Ok(t)) ==> tp_cids_ok(t@)
        &&& tp_open(self.tls.view().hs) ==> self.got is None && tp_synced(hs_held(self.tls.view().hs), self.p)
        &&& !tp_open(self.tls.view().hs) ==> self.p is None
    }

    /// TLS's memory, the parser's and the parsed parameters', a term per field (no `..`).
    pub open spec fn mem_len(&self) -> nat {
        let TlsTp { tls, p, got } = *self;
        tls.mem_len() + match p {
            Some(q) => q.mem_len(),
            None => 0,
        } + match got {
            Some(Ok(t)) => t.mem_len(),
            _ => 0,
        }
    }

    /// `got` is the parse of every `PeerParams` in `evs`.
    pub open spec fn ready(&self, evs: Seq<tls::flight::SpecTlsEvent>) -> bool {
        forall|i: int| 0 <= i < evs.len() && (#[trigger] evs[i]) is PeerParams ==> (self.got matches Some(r) && tp_parsed(
            r,
            evs[i]->PeerParams_0,
        ))
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            // The parser is there only while a ClientHello may still come, and the parsed parameters only after.
            self.mem_len() <= mem_tls() + if tp_open(self.view().hs) {
                quic::tp_ids::mem_ids() + tp_mem_max()
            } else {
                tp_mem_max()
            },
            tls::rfc8446::rfc8446_server(self.view().cfg, self.view().tp, self.view().wire),
            tls::api_spec::tls_left_ok(self.view()),
    {
        lemma_held_open(self.tls.view().hs);
        if let Some(Ok(t)) = self.got {
            t.lemma_mem();
        }
        self.tls.lemma_wf();
        if let Some(q) = self.p {
            q.lemma_wf();
        }
    }

    /// A new handshake's: no parameters yet.
    pub fn new(tls: T) -> (r: Self)
        requires
            tls.wf(),
            tls.view().hs.phase is Start,
            tls.view().hs.initial.len() == 0,
        ensures
            r.wf(),
            r.view() == tls.view(),
            r.tls == tls,
    {
        proof {
            lemma_held_start(tls.view().hs);
        }
        TlsTp { tls, p: None, got: None }
    }

    /// The parser reads on to `t`, the parameters' first bytes of `n`.
    #[verifier::spinoff_prover]
    fn read_on(p: Option<TpParser>, t: &[u8], n: usize, Ghost(h): Ghost<Option<(Seq<u8>, nat)>>, Ghost(d): Ghost<nat>,
        Tracked(b): Tracked<&mut Budget>) -> (q: TpParser)
        requires
            tp_synced(h, p),
            held_ext(h, Some((t@, n as nat)), d),
            t@.len() <= n <= 0xffff,
            old(b).n() >= c_tp_new() + x_tp_feed(d),
        ensures
            q.wf(),
            q.fed() == t@,
            q.total() == n,
            old(b).n() - final(b).n() <= c_tp_new() + x_tp_feed(d),
            sized() ==> final(b).asked() <= old(b).asked() + a_tp(d),
    {
        let mut q = match p {
            Some(q) => q,
            None => TpParser::new(n, Tracked(b)),
        };
        proof {
            quic::tp_exec::TpParser::lemma_wf(&q);
        }
        let k = n - q.left();
        let rest = slice_subrange(t, k, t.len());
        proof {
            assert(t@.take(k as int) =~= q.fed());
            assert(q.fed() + rest@ =~= t@);
            assert(c_tp_byte() * rest@.len() <= c_tp_byte() * d) by (nonlinear_arith)
                requires
                    rest@.len() <= d,
            ;
        }
        q.feed(rest, Tracked(b));
        proof {
            quic::tp_exec::TpParser::lemma_wf(&q);
        }
        q
    }

    /// Where `PeerParams` is in `ev`, if it is.
    pub(super) fn find(ev: &CapVec<TlsEvent>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<usize>)
        requires
            ev.wf(),
            ev@.len() <= EV_CAP,
            old(b).n() >= 0x20,
        ensures
            match r {
                Some(i) => i < ev@.len() && tls_events(ev@)[i as int] is PeerParams,
                None => forall|i: int| 0 <= i < ev@.len() ==> !((#[trigger] tls_events(ev@)[i]) is PeerParams),
            },
            old(b).n() - final(b).n() <= 0x20,
            final(b).asked() <= old(b).asked(),
    {
        tick(Tracked(b), 0x20);
        let mut i: usize = 0;
        while i < ev.len()
            invariant
                ev.wf(),
                old(b).n() - b.n() <= 0x20,
                b.asked() <= old(b).asked(),
                i <= ev@.len(),
                forall|j: int| 0 <= j < i ==> !((#[trigger] tls_events(ev@)[j]) is PeerParams),
            decreases ev@.len() - i,
        {
            assert(tls_events(ev@)[i as int] == ev@[i as int].deep_view());
            if let TlsEvent::PeerParams(_) = ev.index(i) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// `TlsApi::on_crypto`, then the parser reads the bytes it brought.
    #[verifier::spinoff_prover]
    pub fn on_crypto(&mut self, level: Level, data: &[u8], rand: &TlsRand, Tracked(b): Tracked<&mut Budget>)
        -> (r: (Result<(), u64>, CapVec<TlsEvent>))
        requires
            old(self).wf(),
            data@.len() <= MAX_TLS_FEED,
            old(b).n() >= x_tls_tp(data@.len()),
        ensures
            final(self).wf(),
            r.1.wf(),
            r.1@.len() <= EV_CAP,
            tls_step(old(self).view(), level, data@, rand@, final(self).view(), Seq::empty(), tls_events(r.1@), r.0),
            r.0 matches Err(e) ==> allowed_tls_err(old(self).view().cfg, old(self).view().tp, old(self).view().hs, level,
                data@, rand@, e),
            tls_send_bytes(tls_events(r.1@)) <= if level is Initial {
                TLS_SEND_MAX as nat
            } else {
                0
            },
            tls_send_bytes(tls_events(r.1@)) + tls::send_bound::send_pot(final(self).view().hs.phase)
                <= tls::send_bound::send_pot(old(self).view().hs.phase),
            tls_params_fit(tls_events(r.1@)),
            tls_send_bytes(tls_events(r.1@)) + tls::send_bound::send_pot(final(self).view().hs.phase)
                <= tls::send_bound::send_pot(old(self).view().hs.phase),
            final(self).ready(tls_events(r.1@)),
            old(b).n() - final(b).n() <= x_tls_tp(data@.len()),
            sized() ==> final(b).asked() <= old(b).asked() + a_tls(data@.len() as nat),
    {
        hide(spec_on_crypto);
        hide(hs_held);
        let ghost s = self.tls.view();
        let ghost h = hs_held(s.hs);
        let r = self.tls.on_crypto(level, data, rand, Tracked(b));
        let ghost dv = tls_events(r.1@);
        proof {
            theorem_tp_held(s.cfg, s.tp, s.hs, level, data@, rand@);
            theorem_event_discipline(s.cfg, s.tp, s.hs, level, data@, rand@);
            lemma_held_open(self.tls.view().hs);
            assert(Seq::<tls::flight::SpecTlsEvent>::empty() + dv =~= dv);
            if let Ok(evs) = spec_on_crypto(s.cfg, s.tp, s.hs, level, data@, rand@).1 {
                assert(Seq::<tls::flight::SpecTlsEvent>::empty() + evs =~= evs);
            }
        }
        match Self::find(&r.1, Tracked(b)) {
            Some(i) => {
                proof {
                    assert(dv[i as int] == r.1@[i as int].deep_view());
                }
                if let TlsEvent::PeerParams(v) = r.1.index(i) {
                    let mut p: Option<TpParser> = None;
                    core::mem::swap(&mut p, &mut self.p);
                    let q = Self::read_on(p, v.as_slice(), v.len(), Ghost(h), Ghost(data@.len()), Tracked(b));
                    self.got = Some(q.finish(Tracked(b)));
                }
            },
            None => {
                if let Some((t, n)) = self.tls.tp_held() {
                    let mut p: Option<TpParser> = None;
                    core::mem::swap(&mut p, &mut self.p);
                    self.p = Some(Self::read_on(p, t, n, Ghost(h), Ghost(data@.len()), Tracked(b)));
                } else {
                    // The handshake failed with the parameters cut short: nothing reads them any more.
                    let mut p: Option<TpParser> = None;
                    core::mem::swap(&mut p, &mut self.p);
                    if let Some(q) = p {
                        q.drop_empty(Tracked(b));
                    }
                }
            },
        }
        r
    }

    pub fn pending(&self, level: Level) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == !(spec_reader(self.view().hs, level).len() == 0),
    {
        self.tls.pending(level)
    }

    /// TLS's `drop_empty`, and the frees of a parser cut short and of the parameters.
    pub fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            old(b).n() >= c_tls_drop() + 2 * c_tp_end(),
        ensures
            old(b).n() - final(b).n() <= c_tls_drop() + 2 * c_tp_end(),
            final(b).asked() <= old(b).asked(),
    {
        let TlsTp { tls, p, got: _ } = self;
        tls.drop_empty(Tracked(b));
        if let Some(q) = p {
            q.drop_empty(Tracked(b));
        }
        tick(Tracked(b), 0x110);
    }
}

} // verus!

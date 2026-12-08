//! `TlsApi` (SC-1b, design §7.1, §9.5): the TLS handshake's frozen contract, stated over its view `SpecTls`
//! (api_spec.rs). `on_crypto` ensures `tls_step`, `ServerHandshake::on_crypto`'s ensures over the view; its events
//! come back by move, and its error carries the acceptance clause `allowed_tls_err` (rule 5, P7). `sat_TlsApi` shows
//! the contract total: from every state and every input, a result meets it.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::*;
use crate::codes::{ALERT_ILLEGAL_PARAMETER, ALERT_INTERNAL_ERROR, ALERT_UNEXPECTED_MESSAGE, TLS_RAND_LEN};
use crate::config::{ServerConfig, SpecCertChain, SpecSigningKey};
use crate::flight::{Level, SpecTlsEvent, TlsEvent};
#[allow(unused_imports)] // spec-only under plain cargo
use crate::hs_exec::EV_CAP;
#[allow(unused_imports)]
use crate::server::*;
use byteq::budget::Budget;
use byteq::capvec::{CapVec, SlotType};

verus! {

/// `CapVec<TlsEvent>`: an event sits in a slot.
impl SlotType for TlsEvent {

}

/// The events' views, as `tls_step` reads them.
pub open spec fn tls_events(v: Seq<TlsEvent>) -> Seq<SpecTlsEvent> {
    v.map_values(|e: TlsEvent| e.deep_view())
}

/// Cost constants (design §7.5: set with headroom; a fill may lower one, never raise it without a ruling): per byte
/// fed, per ClientHello completed (key exchange, signature, flight keys), per flight built, and `new`'s fixed part.
pub closed spec fn c_tls_byte() -> nat {
    0x200
}

pub closed spec fn c_tls_ch() -> nat {
    0x2_0000
}

/// Raised by F-TLS (ruling R6, coordinator-accepted 2026-12-03): one flight hashes and sends a chain of up to
/// `MAX_CERT_CHAIN` bytes and signs once (`flight_s::x_flight`); `new` zero-fills the two parsers' buffers.
/// Raised by KX-COST to `x_flight`'s proved bound: the key exchange's two P-256 multiplications and the signature at an
/// RSA-4096 key (`c_rsa_sign_max`) are stated work now; SIGN-COST states `sign_cv`'s hashing, `cv_content` and DER work too
/// (`K_SIGN` is `c_sign_pk()`, no allowance).
pub closed spec fn c_tls_flight() -> nat {
    0x6A0_0000
}

pub closed spec fn c_tls_new() -> nat {
    0x3_1000
}

/// The memory one handshake holds at most (T7): its two ClientHello parsers' buffers (CH1's kept fields, the
/// extension bitmaps), our transport parameters and a constant for the fixed-size machines.
pub closed spec fn mem_tls() -> nat {
    0x10_0000
}

/// The constants' values, for the layers that compose them (Task 23's cost and memory sums).
pub proof fn lemma_tls_cost_values()
    ensures
        c_tls_byte() == 0x200,
        c_tls_ch() == 0x2_0000,
        c_tls_flight() == 0x6A0_0000,
        c_tls_new() == 0x3_1000,
        mem_tls() == 0x10_0000,
{
}

/// The handshake's buffers fit its cap (`ServerHandshake::lemma_wf`'s bound).
pub proof fn lemma_mem_tls_parts()
    ensures
        0x3_1400 <= mem_tls(),
{
}

pub open spec fn x_tls_new(tp_len: nat) -> nat {
    c_tls_byte() * (tp_len + 1) + c_tls_new()
}

/// 9b5's `c·(d+1) + K_ch·completions + K_fl·flights`, at the most one call completes: two ClientHellos (CH1, then
/// CH2 after a HelloRetryRequest, in one Initial feed) and their two flights. The client Finished is fed at
/// Handshake, so in another call.
pub open spec fn x_tls_on_crypto(d: nat) -> nat {
    c_tls_byte() * (d + 1) + 2 * c_tls_ch() + 2 * c_tls_flight()
}

/// P7's own limit (Phase 9 spec §3.3): our signing key cannot sign this handshake's CertificateVerify. Only a
/// ClientHello's flight is signed, at Initial; `build_flight` is exact for ECDSA P-256 keys (its Ok iff the spec's
/// flight), so the limit is reachable only while some configured chain's key is not ECDSA P-256.
pub open spec fn tls_signing_unavailable(cfg: Seq<SpecCertChain>, level: Level) -> bool {
    level is Initial && !tls_cfg_ecdsa_only(cfg)
}

/// Every configured chain's key is ECDSA P-256.
pub open spec fn tls_cfg_ecdsa_only(cfg: Seq<SpecCertChain>) -> bool {
    forall|i: int| 0 <= i < cfg.len() ==> cfg[i].key is EcdsaP256
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# Whenever an implementation encounters a fatal error condition, it
//# SHOULD send an appropriate fatal alert and MUST close the connection
//# without sending or receiving any additional data.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# internal_error:  An internal error unrelated to the peer or the
//# correctness of the protocol (such as a memory allocation failure)
//# makes it impossible to continue.
/// The alerts `on_crypto` may fail with (rule 5, P7): the one RFC 8446 prescribes for this input, as
/// `spec_on_crypto` transcribes the handshake (each alert cited at its site there; a failed handshake repeats its
/// alert), or internal_error where our own key cannot sign (`tls_signing_unavailable`).
pub open spec fn allowed_tls_err(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    hs: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    ||| spec_on_crypto(cfg, tp, hs, level, data, rand).1 == Err::<Seq<SpecTlsEvent>, u64>(e)
    ||| e == ALERT_INTERNAL_ERROR && tls_signing_unavailable(cfg, level)
}

/// `allowed_tls_err` is not vacuous: a failed handshake allows only its own alert, and with ECDSA keys only, no
/// internal_error the spec does not prescribe.
proof fn lemma_allowed_tls_err_rejects(old: SpecTls, data: Seq<u8>, rand: Seq<u8>)
    requires
        old.hs.phase is Failed,
        old.hs.err == ALERT_UNEXPECTED_MESSAGE,
    ensures
        allowed_tls_err(old.cfg, old.tp, old.hs, Level::Handshake, data, rand, ALERT_UNEXPECTED_MESSAGE),
        !allowed_tls_err(old.cfg, old.tp, old.hs, Level::Handshake, data, rand, ALERT_ILLEGAL_PARAMETER),
        !allowed_tls_err(old.cfg, old.tp, old.hs, Level::Handshake, data, rand, ALERT_INTERNAL_ERROR),
{
}

/// The view `new` starts from (`ServerHandshake::new`'s ensures): phase Start, both readers empty, the
/// configuration's chains and our transport parameters.
pub open spec fn tls_start(v: SpecTls, cfg: Seq<SpecCertChain>, tp: Seq<u8>) -> bool {
    &&& v.hs.phase is Start
    &&& v.hs.initial.len() == 0
    &&& v.hs.handshake.len() == 0
    &&& v.cfg == cfg
    &&& v.tp == tp
}

pub trait TlsApi<'a>: Sized {
    spec fn view(&self) -> SpecTls;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    /// What callers may use of `wf`.
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.mem_len() <= mem_tls(),
    ;

    fn new(cfg: &'a ServerConfig, local_tp: Vec<u8>, Tracked(b): Tracked<&mut Budget>) -> (r: Self)
        requires
            cfg.wf(),
            local_tp@.len() <= 1024,
            old(b).n() >= x_tls_new(local_tp@.len() as nat),
        ensures
            r.wf(),
            tls_start(r.view(), cfg@, local_tp@),
            old(b).n() - final(b).n() <= x_tls_new(local_tp@.len() as nat),
    ;

    /// The CRYPTO bytes `data` at `level`; the result and the events, by move: at most `EV_CAP` of them
    /// (`theorem_events_bound`), in slots made at that length.
    fn on_crypto(
        &mut self,
        level: Level,
        data: &[u8],
        rand: &[u8; TLS_RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Result<(), u64>, CapVec<TlsEvent>))
        requires
            old(self).wf(),
            data@.len() <= MAX_TLS_FEED,
            old(b).n() >= x_tls_on_crypto(data@.len() as nat),
        ensures
            final(self).wf(),
            r.1.wf(),
            r.1@.len() <= EV_CAP,
            tls_step(
                old(self).view(),
                level,
                data@,
                rand@,
                final(self).view(),
                Seq::empty(),
                tls_events(r.1@),
                r.0,
            ),
            r.0 matches Err(e) ==> allowed_tls_err(
                old(self).view().cfg,
                old(self).view().tp,
                old(self).view().hs,
                level,
                data@,
                rand@,
                e,
            ),
            old(b).n() - final(b).n() <= x_tls_on_crypto(data@.len() as nat),
    ;

    /// Bytes left at `level` that no expected message will consume (RFC 9001 §4.1.3).
    fn pending(&self, level: Level) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == !(spec_reader(self.view().hs, level).len() == 0),
    ;
}

/// `TlsApi` is satisfiable (design §7.3), and totally so: `new`'s ensures hold of a view, and from every view and
/// every `on_crypto` input the spec's own outcome meets `tls_step` and, on an error, `allowed_tls_err`.
#[allow(non_snake_case)]
pub proof fn sat_TlsApi(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    old: SpecTls,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
) -> (r: (SpecTls, SpecTls, Result<(), u64>, Seq<SpecTlsEvent>))
    ensures
        tls_start(r.0, cfg, tp),
        tls_step(old, level, data, rand, r.1, Seq::empty(), r.3, r.2),
        r.2 matches Err(e) ==> allowed_tls_err(old.cfg, old.tp, old.hs, level, data, rand, e),
        r.3.len() <= EV_CAP,
{
    theorem_events_bound(old.cfg, old.tp, old.hs, level, data, rand);
    let s0 = SpecServerHs {
        phase: crate::server::SpecPhase::Start,
        initial: Seq::empty(),
        handshake: Seq::empty(),
        transcript: Seq::empty(),
        ch1: None,
        client_vd: Seq::empty(),
        err: 0,
    };
    let (s2, res) = spec_on_crypto(old.cfg, old.tp, old.hs, level, data, rand);
    let new = SpecTls { hs: s2, ..old };
    match res {
        Err(e) => (SpecTls { hs: s0, cfg, tp }, new, Err::<(), u64>(e), Seq::empty()),
        Ok(evs) => {
            assert(Seq::<SpecTlsEvent>::empty() + evs =~= evs);
            (SpecTls { hs: s0, cfg, tp }, new, Ok::<(), u64>(()), evs)
        },
    }
}

} // verus!

//! `ServerHandshake` on the incremental machines (fill TLS-3, 9b5 Task 16): each CRYPTO byte goes once through the
//! framer (`Framer`, P1) and the ClientHello parser (`ChParser`, P3-P5) or the Finished token (`FinTok`, P2), and the
//! ClientHello's bytes once into the transcript stream (`Sha256Stream`, P6). A completed message is decided from that
//! bounded state: no message is buffered, re-read or re-hashed, so a call costs `c·(d + 1)` plus a constant per
//! completed message (`x_tls_on_crypto`). The view (`SpecServerHs`) keeps the spec's readers and transcript as ghost
//! state, and the functional ensures are `server.rs`'s `spec_on_crypto`, text unchanged.
//!
//! The budgeted forms (`_b`) are the masters; their budget-less twins (generated, `tools/tls_twin.py`) serve quictls's
//! glue, which holds no budget yet (F-TLS ruling R1, the T17 template), and go when it converts.
use crate::ch_machine::*;
use crate::ch_parser::*;
use crate::codes::*;
use crate::config::*;
use crate::flight::*;
use crate::flight_s::*;
use crate::hs_machine::*;
use crate::negotiate::*;
use crate::server::*;
use crate::transcript::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::ext::SpecExt;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::schedule::*;
#[allow(unused_imports)]
use crate::server_msgs::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// =============================================================================
// Spec helpers
// =============================================================================

/// The parser's table: the configuration's scheme table (`ch_step` reads only `d`).
pub open spec fn tab_of(d: Seq<u16>) -> CfgTable {
    CfgTable { d, chain_masks: seq![], key_bits: seq![] }
}

/// A message's body bytes seen so far (after the 4-byte header).
pub open spec fn body_of(r: Seq<u8>) -> Seq<u8> {
    if r.len() < 4 {
        seq![]
    } else {
        r.skip(4)
    }
}

/// The events one call returns at most: a HelloRetryRequest and a five-event flight (`theorem_events_bound`).
pub const EV_CAP: usize = 6;

/// One byte's machine steps (the framer, the parser or the Finished token, and the loop's bookkeeping).
pub const C_STEP: u64 = 16;

/// The bound on one completed message: the parser's verdict and negotiation, a HelloRetryRequest, or the flight.
pub open spec fn x_step() -> nat {
    0x4000 + x_flight()
}

proof fn lemma_body_push(r: Seq<u8>, b: u8)
    ensures
        r.len() >= 4 ==> body_of(r.push(b)) == body_of(r).push(b),
        r.len() < 4 ==> body_of(r.push(b)) == body_of(r) || r.len() == 3,
        r.len() == 3 ==> body_of(r.push(b)) == Seq::<u8>::empty(),
{
    if r.len() >= 4 {
        assert(r.push(b).skip(4) =~= r.skip(4).push(b));
    }
    if r.len() == 3 {
        assert(r.push(b).skip(4) =~= Seq::<u8>::empty());
    }
}

/// `spec_step` on a ClientHello (phase Start or HrrSent), case by case, so the exec sees it hidden.
#[verifier::spinoff_prover]
pub proof fn lemma_step_ch(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        s.phase is Start || s.phase is HrrSent,
    ensures
        ({
            let h = s.phase is HrrSent;
            let st = spec_step(cfg, tp, s, m, rand);
            &&& rfc_client_hello(m.skip(4)) matches Err(e) ==> st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e)
            &&& rfc_client_hello(m.skip(4)) matches Ok(ch) ==> {
                &&& h && !spec_ch2_same(s.ch1->Some_0, s.ch1_exts, ch, spec_ch_exts(m.skip(4))) ==> st == Err::<
                    (SpecServerHs, Seq<SpecTlsEvent>),
                    u64,
                >(ALERT_ILLEGAL_PARAMETER)
                &&& (!h || spec_ch2_same(s.ch1->Some_0, s.ch1_exts, ch, spec_ch_exts(m.skip(4)))) ==> match rfc_negotiate(ch, cfg, h) {
                    Err(e) => st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
                    Ok(Choice::Retry) => if h {
                        st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(ALERT_ILLEGAL_PARAMETER)
                    } else {
                        let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                        st == Ok::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(
                            (
                                SpecServerHs {
                                    phase: SpecPhase::HrrSent,
                                    transcript: spec_message_hash(m) + hrr,
                                    ch1: Some(ch),
                                    ch1_exts: spec_ch_exts(m.skip(4)),
                                    ..s
                                },
                                seq![SpecTlsEvent::Send { level: Level::Initial, data: hrr }],
                            ),
                        )
                    },
                    Ok(Choice::Proceed { chain, scheme, share }) => st == match spec_flight(
                        cfg,
                        tp,
                        if h { s.transcript + m } else { m },
                        ch,
                        chain as nat,
                        scheme,
                        share as nat,
                        rand,
                    ) {
                        Err(e) => Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
                        Ok(f) => Ok(
                            (
                                SpecServerHs {
                                    phase: SpecPhase::WaitFinished,
                                    transcript: seq![],
                                    ch1: None,
                                    client_vd: f.client_vd,
                                    ..s
                                },
                                f.events,
                            ),
                        ),
                    },
                }
            }
        }),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
}

/// `lemma_step_ch` in phase Start (no CH1 to compare against).
#[verifier::spinoff_prover]
pub proof fn lemma_step_ch1(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        s.phase is Start,
    ensures
        ({
            let st = spec_step(cfg, tp, s, m, rand);
            &&& rfc_client_hello(m.skip(4)) matches Err(e) ==> st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e)
            &&& rfc_client_hello(m.skip(4)) matches Ok(ch) ==> {
                &&& match rfc_negotiate(ch, cfg, false) {
                    Err(e) => st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
                    Ok(Choice::Retry) => {
                        let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                        st == Ok::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(
                            (
                                SpecServerHs {
                                    phase: SpecPhase::HrrSent,
                                    transcript: spec_message_hash(m) + hrr,
                                    ch1: Some(ch),
                                    ch1_exts: spec_ch_exts(m.skip(4)),
                                    ..s
                                },
                                seq![SpecTlsEvent::Send { level: Level::Initial, data: hrr }],
                            ),
                        )
                    },
                    Ok(Choice::Proceed { chain, scheme, share }) => st == match spec_flight(
                        cfg,
                        tp,
                        m,
                        ch,
                        chain as nat,
                        scheme,
                        share as nat,
                        rand,
                    ) {
                        Err(e) => Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
                        Ok(f) => Ok(
                            (
                                SpecServerHs {
                                    phase: SpecPhase::WaitFinished,
                                    transcript: seq![],
                                    ch1: None,
                                    client_vd: f.client_vd,
                                    ..s
                                },
                                f.events,
                            ),
                        ),
                    },
                }
            }
        }),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    lemma_step_ch(cfg, tp, s, m, rand);
}

/// CH2's step once it parses and matches CH1 (`spec_step`'s HrrSent case): negotiation, then the flight over the
/// transcript `tr`.
#[verifier::opaque]
pub open spec fn ch2_out(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    ch: SpecClientHello,
    tr: Seq<u8>,
    rand: Seq<u8>,
) -> Result<(SpecServerHs, Seq<SpecTlsEvent>), u64> {
    match rfc_negotiate(ch, cfg, true) {
        Err(e) => Err(e),
        Ok(Choice::Retry) => Err(ALERT_ILLEGAL_PARAMETER),
        Ok(Choice::Proceed { chain, scheme, share }) => match spec_flight(
            cfg,
            tp,
            tr,
            ch,
            chain as nat,
            scheme,
            share as nat,
            rand,
        ) {
            Err(e) => Err(e),
            Ok(f) => Ok(
                (
                    SpecServerHs {
                        phase: SpecPhase::WaitFinished,
                        transcript: seq![],
                        ch1: None,
                        client_vd: f.client_vd,
                        ..s
                    },
                    f.events,
                ),
            ),
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# Whenever an implementation encounters a fatal error condition, it
//# SHOULD send an appropriate fatal alert and MUST close the connection
//# without sending or receiving any additional data.
/// Rule 5: one message's step fails only as `spec_step` says (each alert cited at its site in server.rs).
pub open spec fn allowed_step_err(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    spec_step(cfg, tp, s, m, rand) == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e)
}

/// `allowed_step_err` is not vacuous: once the handshake is complete, a message is unexpected_message only.
proof fn lemma_allowed_step_err_rejects(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        s.phase is Complete,
    ensures
        !allowed_step_err(cfg, tp, s, m, rand, ALERT_ILLEGAL_PARAMETER),
        allowed_step_err(cfg, tp, s, m, rand, ALERT_UNEXPECTED_MESSAGE),
{
}

/// RFC 8446 §4.1.2: CH2 is refused, with illegal_parameter, exactly when it changes what it must repeat of CH1.
fn ch2_check(
    cmp: bool,
    Ghost(c1): Ghost<SpecClientHello>,
    Ghost(x1): Ghost<Seq<SpecExt>>,
    Ghost(c2): Ghost<SpecClientHello>,
    Ghost(x2): Ghost<Seq<SpecExt>>,
) -> (r: Result<(), u64>)
    requires cmp == !spec_ch2_same(c1, x1, c2, x2),
    ensures
        r is Ok <==> spec_ch2_same(c1, x1, c2, x2),
        r matches Err(e) ==> ch2_allowed_err(c1, x1, c2, x2, e),
{
    if cmp { Err(ALERT_ILLEGAL_PARAMETER) } else { Ok(()) }
}

/// `spec_step` on ClientHello2 through `ch2_out`.
pub proof fn lemma_step_ch2(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        s.phase is HrrSent,
    ensures
        ({
            let st = spec_step(cfg, tp, s, m, rand);
            &&& rfc_client_hello(m.skip(4)) matches Err(e) ==> st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e)
            &&& rfc_client_hello(m.skip(4)) matches Ok(ch) ==> if !spec_ch2_same(s.ch1->Some_0, s.ch1_exts, ch, spec_ch_exts(m.skip(4))) {
                st == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(ALERT_ILLEGAL_PARAMETER)
            } else {
                st == ch2_out(cfg, tp, s, ch, s.transcript + m, rand)
            }
        }),
{
    lemma_step_ch(cfg, tp, s, m, rand);
    reveal(ch2_out);
}

/// What `on_crypto`'s loop does with the bytes of one message.
pub enum MsgOut {
    Next(usize),
    Done,
    Failed(u64),
}

/// The drain from `data[i..]` on: `spec_on_crypto`'s, as the loop sees it.
pub open spec fn drain_from(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    i: nat,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
) -> (SpecServerHs, Result<Seq<SpecTlsEvent>, u64>) {
    spec_drain(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data.skip(i as int)), level, rand, acc)
}

/// Room in the event buffer for what the phase can still emit in this call.
pub open spec fn evs_room(p: SpecPhase, n: nat) -> bool {
    &&& p is Start ==> n == 0
    &&& p is HrrSent ==> n <= 1
    &&& p is WaitFinished ==> n == 0
}

proof fn lemma_msg_room(spent: int, i: int, n: int, done: nat)
    requires
        spent <= 0x80 + (C_STEP + 4) * i + done * (x_step() + 0x100),
        0 <= i < n,
        done <= 1,
    ensures
        spent + (C_STEP + 4) * (n - i) + x_step() + 0x100 <= crate::api::x_tls_on_crypto(n as nat),
{
    crate::api::lemma_tls_cost_values();
    assert(C_STEP == 16);
    let x = x_step() + 0x100;
    assert(x == 0x695_4784);
    assert(done * x <= x) by (nonlinear_arith)
        requires
            done <= 1,
            x >= 0,
    ;
    assert(20 * (n - i) + 20 * i == 20 * n);
}

proof fn lemma_msg_next_cost(spent0: int, spent1: int, i: int, j: int, done: nat)
    requires
        spent0 <= 0x80 + (C_STEP + 4) * i + done * (x_step() + 0x100),
        spent1 - spent0 <= (C_STEP + 4) * (j - i) + x_step() + 0x100,
    ensures
        spent1 <= 0x80 + (C_STEP + 4) * j + (done + 1) * (x_step() + 0x100),
{
    assert(spent1 <= 0x80 + (C_STEP + 4) * j + (done + 1) * (x_step() + 0x100)) by (nonlinear_arith)
        requires
            spent0 <= 0x80 + (C_STEP + 4) * i + done * (x_step() + 0x100),
            spent1 - spent0 <= (C_STEP + 4) * (j - i) + x_step() + 0x100,
    ;
}

proof fn lemma_msg_done_cost(spent0: int, spent1: int, i: int, n: int, done: nat)
    requires
        spent0 <= 0x80 + (C_STEP + 4) * i + done * (x_step() + 0x100),
        spent1 - spent0 <= (C_STEP + 4) * (n - i) + x_step() + 0x100,
        0 <= i < n,
        done <= 1,
    ensures
        spent1 <= crate::api::x_tls_on_crypto(n as nat),
{
    lemma_msg_room(spent0, i, n, done);
}

/// What the feed leaves for the message's step.
proof fn lemma_feed_left(b0: int, b1: int, i: int, j: int, n: int)
    requires
        b0 >= (C_STEP + 4) * (n - i) + x_step() + 0x100,
        b0 - b1 <= (C_STEP + 4) * (j - i) + 64,
        i < j <= n,
    ensures
        b1 >= x_step(),
        b1 >= 0x100,
{
    assert(C_STEP == 16);
    assert((C_STEP + 4) * (n - i) == 20 * (n - i));
    assert((C_STEP + 4) * (j - i) == 20 * (j - i));
}

/// The feed and the message's step together.
proof fn lemma_feed_total(b0: int, b1: int, b2: int, i: int, j: int, n: int)
    requires
        b0 - b1 <= (C_STEP + 4) * (j - i) + 64,
        b1 - b2 <= x_step(),
        i < j <= n,
    ensures
        b0 - b2 <= (C_STEP + 4) * (j - i) + x_step() + 0x100,
        b0 - b2 <= (C_STEP + 4) * (n - i) + x_step() + 0x100,
{
    assert(C_STEP == 16);
    assert((C_STEP + 4) * (n - i) == 20 * (n - i));
    assert((C_STEP + 4) * (j - i) == 20 * (j - i));
}

/// One more step fits the per-byte budget.
proof fn lemma_room(spent: int, j: int, start: int, n: int)
    requires
        spent == C_STEP * (j - start),
        start <= j < n,
    ensures
        spent + C_STEP <= (C_STEP + 4) * (n - start),
{
    assert(spent + C_STEP <= (C_STEP + 4) * (n - start)) by (nonlinear_arith)
        requires
            spent == C_STEP * (j - start),
            start <= j < n,
    ;
}

/// The segment's absorb fits what the bytes left.
proof fn lemma_room2(spent: int, j: int, start: int, n: int)
    requires
        spent == C_STEP * (j - start),
        start <= j <= n,
    ensures
        spent + 4 * (j - start) + 64 <= (C_STEP + 4) * (n - start) + 64,
{
    assert(spent + 4 * (j - start) <= (C_STEP + 4) * (n - start)) by (nonlinear_arith)
        requires
            spent == C_STEP * (j - start),
            start <= j <= n,
    ;
}

/// A ClientHello accepted has QUIC's empty legacy_session_id (`ch_pick`'s protocol_violation).
pub(crate) proof fn lemma_ch_sid(body: Seq<u8>)
    requires
        rfc_client_hello(body) is Ok,
    ensures
        rfc_client_hello(body)->Ok_0.legacy_session_id.len() == 0,
{
    lemma_pick_spec(body);
}

/// `ch_run` keeps the CH1 view it starts with.
pub proof fn lemma_ch_run_ch1(cfg: CfgTable, s: ChS, q: Seq<u8>)
    ensures
        ch_run(cfg, s, q).ch1 == s.ch1,
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_ch_run_ch1(cfg, s, q.drop_last());
    }
}

/// A ClientHello without key_share has no share summary.
proof fn lemma_no_ks(s: ChS)
    requires
        ch_result(s) is Ok,
        ch_result(s)->Ok_0.key_shares is None,
    ensures
        ch_ks_cnt(s) == 0,
        ch_ks_sec(s) is None,
{
}

// =============================================================================
// The struct
// =============================================================================

pub struct ServerHandshake<'a> {
    cfg: &'a ServerConfig,
    /// Our transport parameters, copied at `new` into a buffer made at their exact length (`CapVec::new`, then
    /// `into_vec` at full length), so `mem_len`'s length is the allocation's (premise (vi)); the caller's `Vec` may
    /// hold more than its length (docs/rca/2026-12-09-tls-local-tp-capacity.md).
    local_tp: Vec<u8>,
    phase: SpecPhase,
    /// The spec's readers (ghost) and their lengths.
    rd_i: Ghost<Seq<u8>>,
    rd_h: Ghost<Seq<u8>>,
    n_i: usize,
    n_h: usize,
    /// The current message at the expected level.
    fr: Framer,
    /// The keeping parser (the ClientHello, or CH1 once a HelloRetryRequest is sent) and the one armed for CH2.
    p1: ChParser,
    p2: ChParser,
    fin: FinTok,
    /// The transcript stream: the spec's transcript and the current ClientHello's bytes.
    hash: Sha256Stream,
    tr: Ghost<Seq<u8>>,
    ch1: Ghost<Option<SpecClientHello>>,
    /// CH1's body, once a HelloRetryRequest is sent.
    b1: Ghost<Seq<u8>>,
    /// CH1's extensions, once a HelloRetryRequest is sent.
    x1: Ghost<Seq<SpecExt>>,
    client_vd: [u8; 32],
    err: u64,
}

impl<'a> View for ServerHandshake<'a> {
    type V = SpecServerHs;

    closed spec fn view(&self) -> SpecServerHs {
        SpecServerHs {
            phase: self.phase,
            initial: self.rd_i@,
            handshake: self.rd_h@,
            transcript: self.tr@,
            ch1: self.ch1@,
            ch1_exts: self.x1@,
            client_vd: self.client_vd@,
            err: self.err,
        }
    }
}

proof fn lemma_or_xor(acc: u8, x: u8, y: u8)
    ensures
        ((acc | (x ^ y)) == 0) <==> (acc == 0 && x == y),
{
    assert(((acc | (x ^ y)) == 0) <==> (acc == 0 && x == y)) by (bit_vector);
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.4
//# Recipients of Finished messages MUST verify that the contents are
//# correct and if incorrect MUST terminate the connection with a
//# "decrypt_error" alert.
/// Every byte is read, no early exit (a CT root, tools/ct-driver/manifest-parsers.txt).
#[ct::secret(a, b)]
fn ct_eq32(a: &[u8; 32], b: &[u8; 32]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            (acc == 0) <==> (forall|j: int| 0 <= j < i ==> a@[j] == b@[j]),
        decreases 32 - i,
    {
        proof {
            lemma_or_xor(acc, a@[i as int], b@[i as int]);
        }
        acc = acc | (a[i] ^ b[i]);
        i += 1;
    }
    if acc == 0 {
        assert(a@ =~= b@);
    } else {
        let ghost j = choose|j: int| 0 <= j < 32 && a@[j] != b@[j];
        assert(a@[j] != b@[j]);
    }
    acc == 0
}

fn expected(p: &SpecPhase) -> (r: Option<(Level, u8)>)
    ensures
        r == spec_expected(*p),
{
    match p {
        SpecPhase::Start => Some((Level::Initial, HT_CLIENT_HELLO)),
        SpecPhase::HrrSent => Some((Level::Initial, HT_CLIENT_HELLO)),
        SpecPhase::WaitFinished => Some((Level::Handshake, HT_FINISHED)),
        _ => None,
    }
}

fn same_level(a: Level, b: Level) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (Level::Initial, Level::Initial) => true,
        (Level::Handshake, Level::Handshake) => true,
        (Level::OneRtt, Level::OneRtt) => true,
        _ => false,
    }
}

/// An empty event buffer (an error returns no event).
fn no_events() -> (r: CapVec<TlsEvent>)
    ensures
        r.wf(),
        r@ == Seq::<TlsEvent>::empty(),
{
    CapVec::new(0)
}

impl<'a> ServerHandshake<'a> {
    pub closed spec fn cfg_view(&self) -> Seq<SpecCertChain> {
        self.cfg@
    }

    pub closed spec fn tp_view(&self) -> Seq<u8> {
        self.local_tp@
    }

    pub closed spec fn tab(&self) -> CfgTable {
        tab_of(self.cfg.d())
    }

    /// The memory the handshake holds, a term per field (CMEM-R1: a new field must be given its term here;
    /// docs/rca/2026-12-09-tls-local-tp-capacity.md): the two parsers', our transport parameters (made at their exact
    /// length by `new` and never changed after, so the length is the allocation's: premise (vi)) and its own bytes
    /// (0x1000, the parsers' and machines' inline state included; rustc checks `size_of` against it after the module; a
    /// literal because a named const here cost ch2_done 1M rlimit). `cfg` is the caller's; every other field owns no
    /// heap (the `needs_drop` assert after the module).
    pub closed spec fn mem_len(&self) -> nat {
        let ServerHandshake {
            cfg: _, local_tp, phase: _, rd_i: _, rd_h: _, n_i: _, n_h: _, fr: _, p1, p2, fin: _, hash: _, tr: _, ch1: _,
            b1: _, x1: _, client_vd: _, err: _,
        } = *self;
        p1.mem_len() + p2.mem_len() + local_tp@.len() + 0x1000
    }

    /// The parts no message changes.
    pub closed spec fn fixed_ok(&self) -> bool {
        &&& self.cfg.wf()
        &&& self.local_tp@.len() <= 1024
        &&& self.fr.wf()
        &&& self.fin.wf()
        &&& self.hash.wf()
        &&& self.p1.wf()
        &&& self.p1.keeps()
        &&& self.p2.wf()
        &&& !self.p2.keeps()
        &&& self.p1.mem_len() <= 0x1_8000
        &&& self.p2.mem_len() <= 0x1_8000
        &&& self.p1.tab_ok(self.cfg.d())
        &&& self.p2.tab_ok(self.cfg.d())
    }

    /// The current message's machines over its bytes `r` so far (`mach_f` of exactly the fields it reads).
    pub closed spec fn mach_ok(&self, r: Seq<u8>) -> bool {
        mach_f(self.phase, self.tab(), self.fr, self.p1, self.p2, self.fin, r)
    }

    /// CH1, kept by `p1`, once a HelloRetryRequest is sent.
    #[verifier::opaque]
    pub closed spec fn hrr_ok(&self) -> bool {
        &&& rfc_client_hello(self.b1@) is Ok
        &&& self.ch1@ == Some(rfc_client_hello(self.b1@)->Ok_0)
        &&& self.x1@ == spec_ch_exts(self.b1@)
        &&& self.tr@.len() == 36 + HRR_LEN
        &&& self.p1@ == ch_run(self.tab(), ch_init(None), self.b1@)
    }

    /// The phase's invariant over the readers `ri` (Initial) and `rh` (Handshake); `dec`: the current message has
    /// just been decided by its last byte.
    #[verifier::opaque]
    pub closed spec fn phase_ok(&self, ri: Seq<u8>, rh: Seq<u8>, dec: bool) -> bool {
        match self.phase {
            SpecPhase::Start => {
                &&& self.mach_ok(ri)
                &&& dec_ok(ri, HT_CLIENT_HELLO, dec)
                &&& self.p2.fresh()
                &&& self.p2@ == ch_init(None)
                &&& self.hash@ == ri
                &&& rh.len() == 0
                &&& self.tr@.len() == 0
                &&& self.ch1@ is None
            },
            SpecPhase::HrrSent => {
                &&& self.mach_ok(ri)
                &&& dec_ok(ri, HT_CLIENT_HELLO, dec)
                &&& self.hrr_ok()
                &&& self.hash@ == self.tr@ + ri
                &&& rh.len() == 0
            },
            SpecPhase::WaitFinished => {
                &&& self.mach_ok(rh)
                &&& dec_ok(rh, HT_FINISHED, dec)
                &&& self.tr@.len() == 0
                &&& self.ch1@ is None
            },
            _ => self.tr@.len() == 0 && self.ch1@ is None,
        }
    }

    /// After a step: the machines start the next message, whose readers are empty (the Handshake reader is, whenever
    /// Finished is next: nothing reaches it before the flight).
    #[verifier::opaque]
    pub closed spec fn new_msg_ok(&self) -> bool {
        &&& self.phase_ok(seq![], seq![], false)
        &&& !(self.phase is Failed)
        &&& !(self.phase is Start)
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.fixed_ok()
        &&& self.n_i == self.rd_i@.len()
        &&& self.n_h == self.rd_h@.len()
        &&& spec_hs_inv(self@)
        &&& self.phase_ok(self.rd_i@, self.rd_h@, false)
    }

    /// The framer's view, whatever the phase.
    proof fn lemma_mach_fr(&self, r: Seq<u8>, level: Level, ty: u8)
        requires
            self.mach_ok(r),
            spec_expected(self.phase) == Some((level, ty)),
        ensures
            self.fr@ == hs_run(hs_init(), r, ty),
    {
        reveal(mach_f);
    }

    /// What the phase invariant says of the current message's bytes `r` at `level`.
    proof fn lemma_phase_facts(&self, level: Level, ty: u8, r: Seq<u8>, dec: bool)
        requires
            spec_expected(self.phase) == Some((level, ty)),
            self.phase_ok(
                if level is Initial { r } else { self.rd_i@ },
                if level is Handshake { r } else { self.rd_h@ },
                dec,
            ),
        ensures
            self.fr@ == hs_run(hs_init(), r, ty),
            dec_ok(r, ty, dec),
            self@.transcript.len() <= 0x1000,
            level is Initial ==> self.rd_h@.len() == 0,
    {
        reveal(ServerHandshake::phase_ok);
        reveal(ServerHandshake::hrr_ok);
        reveal(mach_f);
    }

    /// The phase invariant reads neither the readers nor their lengths.
    proof fn lemma_phase_frame(&self, o: &Self, ri: Seq<u8>, rh: Seq<u8>, dec: bool)
        requires
            o.phase_ok(ri, rh, dec),
            self.phase == o.phase,
            self.cfg == o.cfg,
            self.fr == o.fr,
            self.p1 == o.p1,
            self.p2 == o.p2,
            self.fin == o.fin,
            self.hash == o.hash,
            self.tr == o.tr,
            self.ch1 == o.ch1,
            self.b1 == o.b1,
            self.x1 == o.x1,
        ensures
            self.phase_ok(ri, rh, dec),
    {
        reveal(ServerHandshake::phase_ok);
        reveal(ServerHandshake::hrr_ok);
    }

    /// The state right after a HelloRetryRequest: CH1 kept, the transcript restarted, CH2 next.
    proof fn lemma_hrr_new(&self)
        requires
            self.phase is HrrSent,
            self.fr@ == hs_init(),
            self.tr@.len() == 36 + HRR_LEN,
            self.hash@ == self.tr@,
            rfc_client_hello(self.b1@) is Ok,
            self.ch1@ == Some(rfc_client_hello(self.b1@)->Ok_0),
            self.x1@ == spec_ch_exts(self.b1@),
            self.p1@ == ch_run(self.tab(), ch_init(None), self.b1@),
            self.p2@ == ch_init(Some(ch_kept(self.p1@))),
            self.p2.count() == 0,
        ensures
            self.hrr_ok(),
            self.new_msg_ok(),
    {
        reveal(ServerHandshake::hrr_ok);
        reveal(ServerHandshake::new_msg_ok);
        reveal(ServerHandshake::phase_ok);
        reveal(mach_f);
        assert(body_of(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
        assert(self.tr@ + Seq::<u8>::empty() =~= self.tr@);
    }

    /// What CH2's step reads of CH1 (kept by `p1`) and of CH2's parser.
    proof fn lemma_ch2_facts(&self, m: Seq<u8>)
        requires
            self.phase is HrrSent,
            self.hrr_ok(),
            self.hash@ == self.tr@ + m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            self.p2@ == ch_run(self.tab(), ch_init(Some(ch_kept(self.p1@))), m.skip(4)),
        ensures
            ch_result(self.p2@) == rfc_client_hello(m.skip(4)),
            rfc_client_hello(self.b1@) is Ok,
            ch_result(self.p1@) == rfc_client_hello(self.b1@),
            self@.ch1 == Some(rfc_client_hello(self.b1@)->Ok_0),
            self.hash@.len() <= 0x2_0000,
            rfc_client_hello(m.skip(4)) is Ok ==> {
                let c1 = rfc_client_hello(self.b1@)->Ok_0;
                let ch = rfc_client_hello(m.skip(4))->Ok_0;
                &&& cmp_flag(self.p2@) == !spec_ch2_same(c1, self@.ch1_exts, ch, spec_ch_exts(m.skip(4)))
                &&& !cmp_flag(self.p2@) ==> ch_kept(self.p1@).transport_params == ch.transport_params
            },
    {
        reveal(ServerHandshake::hrr_ok);
        let tab = self.tab();
        let b1 = self.b1@;
        theorem_ch(tab, b1);
        theorem_ch_any(tab, Some(ch_kept(self.p1@)), m.skip(4));
        theorem_ch2(tab, b1, m.skip(4));
        theorem_ch_kept(tab, b1);
        assert(MAX_HS_BODY == 0x1_0000) by (compute);
    }

    /// The decided message's bytes `r1`: what the framer reads is `rfc_next_message`'s answer, never "not yet".
    proof fn lemma_dec_msg(&self, level: Level, ty: u8, r1: Seq<u8>)
        requires
            spec_expected(self.phase) == Some((level, ty)),
            self.phase_ok(
                if level is Initial { r1 } else { self.rd_i@ },
                if level is Handshake { r1 } else { self.rd_h@ },
                true,
            ),
        ensures
            hs_decided(self.fr@, ty),
            hs_read(self.fr@, ty) == rfc_next_message(r1, ty),
            rfc_next_message(r1, ty) != Ok::<Option<nat>, u64>(None),
            rfc_next_message(r1, ty) matches Ok(Some(n)) ==> n == r1.len(),
            0 < r1.len() <= 5 + MAX_HS_BODY,
            self@.transcript.len() <= 0x1000,
            level is Initial ==> self.rd_h@.len() == 0,
    {
        self.lemma_phase_facts(level, ty, r1, true);
        assert(r1.drop_last().push(r1.last()) =~= r1);
        lemma_fr_open(r1.drop_last(), ty);
        lemma_fr_close(r1.drop_last(), r1.last(), ty);
        assert(MAX_HS_BODY == 0x1_0000) by (compute);
    }

    /// A ClientHello's parser summaries, as negotiation and the flight read them.
    proof fn lemma_ch_sums(&self, pv: ChS, ch1: Option<ChKeptView>, body: Seq<u8>, ch: SpecClientHello, o: &ChOut)
        requires
            self.cfg.wf(),
            pv == ch_run(self.tab(), ch_init(ch1), body),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(pv),
        ensures
            sums_ok(ch, self.cfg.d(), o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt, o.ks_sec),
            ch_result(pv) == Ok::<SpecClientHello, u64>(ch),
            ch.key_shares matches Some(ks) ==> ch_ks_cnt(pv) == ks.len() && ch_ks_sec(pv) == scan_share(ks, 0),
            ch.key_shares is None ==> ch_ks_cnt(pv) == 0,
            ch1 is None ==> ch_kept(pv).transport_params == ch.transport_params,
    {
        if ch1 is None { lemma_kept_tp(self.tab(), body); }
        theorem_ch_any(self.tab(), ch1, body);
        self.cfg.lemma_caps();
        theorem_ch_masks_any(self.tab(), ch1, body);
        if ch.key_shares is None {
            lemma_no_ks(pv);
        }
    }

    /// After a step, the machines start the next message over empty readers.
    proof fn lemma_new_msg_phase(&self)
        requires
            self.new_msg_ok(),
            !(self.phase is HrrSent) || self.rd_i@.len() == 0,
            (self.phase is HrrSent || self.phase is WaitFinished) ==> self.rd_h@.len() == 0,
        ensures
            self.phase_ok(self.rd_i@, self.rd_h@, false),
    {
        reveal(ServerHandshake::new_msg_ok);
        reveal(ServerHandshake::phase_ok);
        if self.phase is HrrSent {
            assert(self.rd_i@ =~= seq![]);
        }
        if self.phase is HrrSent || self.phase is WaitFinished {
            assert(self.rd_h@ =~= seq![]);
        }
    }

    /// `wf` from its parts: the readers' bound comes from `theorem_reader_bound`.
    proof fn lemma_wf_back(&self)
        requires
            self.fixed_ok(),
            self.n_i == self.rd_i@.len(),
            self.n_h == self.rd_h@.len(),
            self.phase_ok(self.rd_i@, self.rd_h@, false),
            spec_readers_ok(self@),
        ensures
            self.wf(),
    {
        reveal(ServerHandshake::phase_ok);
        reveal(ServerHandshake::hrr_ok);
    }

    /// What callers may use of `wf`.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.cfg_view().len() >= 1,
            forall|i: int| 0 <= i < self.cfg_view().len() ==> chain_wf(#[trigger] self.cfg_view()[i]),
            self.tp_view().len() <= 1024,
            spec_hs_inv(self@),
            self.mem_len() <= 0x3_1400,
    {
    }

    /// Bytes left at `level` that no expected message will consume (RFC 9001 §4.1.3, 4c).
    pub fn pending(&self, level: Level) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == !(spec_reader(self@, level).len() == 0),
    {
        match level {
            Level::Initial => self.n_i > 0,
            Level::Handshake => self.n_h > 0,
            Level::OneRtt => false,
        }
    }

    /// The client's transport parameters so far (`tp_held::hs_held`) and their declared length: a slice of the
    /// parser's kept bytes, found in constant time.
    pub fn tp_held(&self) -> (r: Option<(&[u8], usize)>)
        requires
            self.wf(),
        ensures
            r is Some == crate::tp_held::hs_held(self@) is Some,
            r matches Some((t, n)) ==> crate::tp_held::hs_held(self@) == Some((t@, n as nat)) && t@.len() <= n <= 0xffff,
    {
        hide(rfc_client_hello);
        hide(ch_run);
        proof {
            reveal(ServerHandshake::phase_ok);
            reveal(ServerHandshake::hrr_ok);
            reveal(mach_f);
            let b = if self.phase is Start { body_of(self.rd_i@) } else { self.b1@ };
            crate::tp_held::lemma_run_tab(self.tab(), tab_of(Seq::empty()), b);
            crate::tp_held::lemma_ch_held_len(b);
            if self.phase is HrrSent {
                crate::tp_held::lemma_held_ok(b);
            }
        }
        match self.phase {
            SpecPhase::Start | SpecPhase::HrrSent => self.p1.held(),
            _ => None,
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc8446#appendix-E.5
    //# In order to allow applications to implement this kind of
    //# processing, TLS implementations MUST provide a way for the
    //# application to determine if the handshake has completed.
    pub fn is_complete(&self) -> (r: bool)
        ensures
            r == (self@.phase is Complete),
    {
        match self.phase {
            SpecPhase::Complete => true,
            _ => false,
        }
    }

    // Secrets are dropped from the state here; memory is not zeroised (TRUSTED: secret lifetime).
    fn fail(&mut self, e: u64)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
        ensures
            final(self)@ == spec_failed(old(self)@, e),
            final(self).wf(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
    {
        self.phase = SpecPhase::Failed;
        self.err = e;
        self.tr = Ghost(Seq::empty());
        self.ch1 = Ghost(None);
        self.client_vd = [0u8; 32];
        assert(self.client_vd@ =~= zeros32());
        proof {
            reveal(ServerHandshake::phase_ok);
        }
    }

    /// Sets `level`'s reader (ghost) and its length; nothing else changes.
    fn set_reader(&mut self, level: Level, Ghost(r): Ghost<Seq<u8>>, n: usize)
        requires
            n == r.len(),
            !(level is OneRtt),
        ensures
            final(self)@ == spec_with_reader(old(self)@, level, r),
            level is Initial ==> final(self).n_i == n && final(self).rd_i@ == r && final(self).rd_h == old(self).rd_h
                && final(self).n_h == old(self).n_h,
            level is Handshake ==> final(self).n_h == n && final(self).rd_h@ == r && final(self).rd_i == old(
                self,
            ).rd_i && final(self).n_i == old(self).n_i,
            final(self).phase == old(self).phase,
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).fr == old(self).fr,
            final(self).p1 == old(self).p1,
            final(self).p2 == old(self).p2,
            final(self).fin == old(self).fin,
            final(self).hash == old(self).hash,
            final(self).tr == old(self).tr,
            final(self).ch1 == old(self).ch1,
            final(self).b1 == old(self).b1,
            final(self).client_vd == old(self).client_vd,
            final(self).err == old(self).err,
    {
        match level {
            Level::Initial => {
                self.rd_i = Ghost(r);
                self.n_i = n;
            },
            _ => {
                self.rd_h = Ghost(r);
                self.n_h = n;
            },
        }
    }
}

/// The current message's machines over its bytes `r` so far: the framer, and the parser or the Finished token.
#[verifier::opaque]
pub open spec fn mach_f(phase: SpecPhase, tab: CfgTable, fr: Framer, p1: ChParser, p2: ChParser, fin: FinTok, r: Seq<u8>) -> bool {
    match phase {
        SpecPhase::Start => {
            &&& fr@ == hs_run(hs_init(), r, HT_CLIENT_HELLO)
            &&& p1@ == ch_run(tab, ch_init(None), body_of(r))
            &&& p1.count() == fr@.seen
        },
        SpecPhase::HrrSent => {
            &&& fr@ == hs_run(hs_init(), r, HT_CLIENT_HELLO)
            &&& p2@ == ch_run(tab, ch_init(Some(ch_kept(p1@))), body_of(r))
            &&& p2.count() == fr@.seen
        },
        SpecPhase::WaitFinished => {
            &&& fr@ == hs_run(hs_init(), r, HT_FINISHED)
            &&& fin@ == fin_run(fin_init(), body_of(r))
            &&& fin@.n == fr@.seen
        },
        _ => true,
    }
}

/// The current message's decision state: open, or decided by its last byte.
pub open spec fn dec_ok(r: Seq<u8>, ty: u8, dec: bool) -> bool {
    if dec {
        &&& hs_decided(hs_run(hs_init(), r, ty), ty)
        &&& r.len() > 0
        &&& !hs_decided(hs_run(hs_init(), r.drop_last(), ty), ty)
    } else {
        !hs_decided(hs_run(hs_init(), r, ty), ty)
    }
}

impl<'a> ServerHandshake<'a> {
    /// One byte through the current message's machines.
    fn step_byte(&mut self, level: Level, ty: u8, x: u8, Ghost(r): Ghost<Seq<u8>>)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).mach_ok(r),
            !hs_decided(old(self).fr@, ty),
            old(self).phase is HrrSent ==> old(self).hrr_ok(),
        ensures
            final(self).fixed_ok(),
            final(self)@ == old(self)@,
            final(self).phase == old(self).phase,
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).b1 == old(self).b1,
            final(self).tr == old(self).tr,
            final(self).hash == old(self).hash,
            final(self).p1 == old(self).p1 || old(self).phase is Start,
            final(self).p2 == old(self).p2 || old(self).phase is HrrSent,
            final(self).mem_len() == old(self).mem_len(),
            final(self).mach_ok(r.push(x)),
            old(self).phase is HrrSent ==> final(self).hrr_ok(),
    {
        reveal(mach_f);
        let ghost tab = self.tab();
        proof {
            self.lemma_mach_fr(r, level, ty);
            lemma_fr_open(r, ty);
            lemma_body_push(r, x);
            assert(r.push(x).drop_last() =~= r);
            assert(body_of(r).push(x).drop_last() =~= body_of(r));
            if self.phase is HrrSent {
                reveal(ServerHandshake::hrr_ok);
                theorem_ch(tab, self.b1@);
                lemma_ch_run_ch1(tab, ch_init(Some(ch_kept(self.p1@))), body_of(r));
            }
            if self.phase is Start {
                lemma_ch_run_ch1(tab, ch_init(None), body_of(r));
            }
        }
        let body = self.fr.in_body(ty);
        self.fr.step(x, ty);
        if body {
            match self.phase {
                SpecPhase::Start => self.p1.step(x, self.cfg.schemes(), Ghost(tab), None),
                SpecPhase::HrrSent => self.p2.step(x, self.cfg.schemes(), Ghost(tab), Some(self.p1.kept())),
                _ => self.fin.step(x),
            }
        }
        proof {
            if self.phase is HrrSent {
                reveal(ServerHandshake::hrr_ok);
            }
        }
    }

    /// After a message's step: the next message at this level from `data[j..]` (already the reader), or the end.
    #[verifier::spinoff_prover]
    fn msg_next(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        j: usize,
        Ghost(rand): Ghost<Seq<u8>>,
        Ghost(acc): Ghost<Seq<SpecTlsEvent>>,
        Ghost(nev): Ghost<nat>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            old(self).new_msg_ok(),
            !(level is OneRtt),
            level is Initial ==> ty == HT_CLIENT_HELLO,
            level is Handshake ==> ty == HT_FINISHED,
            j <= data@.len(),
            spec_reader(old(self)@, level) == data@.skip(j as int),
            (old(self).phase is HrrSent || old(self).phase is WaitFinished) ==> level is Initial
                && old(self).rd_h@.len() == 0,
            old(self).phase is HrrSent ==> nev <= 1,
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).phase == old(self).phase,
            ({
                let d = spec_drain(old(self).cfg@, old(self).local_tp@, old(self)@, level, rand, acc);
                match r {
                    MsgOut::Failed(_) => false,
                    MsgOut::Done => d == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(acc))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(k) => {
                        &&& k == j
                        &&& j < data@.len()
                        &&& d == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            j as nat,
                            rand,
                            acc,
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, nev)
                    },
                }
            }),
    {
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost rest = data@.skip(j as int);
        proof {
            reveal(ServerHandshake::new_msg_ok);
            reveal(ServerHandshake::phase_ok);
            reveal(ServerHandshake::hrr_ok);
        }
        let still = match expected(&self.phase) {
            Some((l, _)) => same_level(l, level),
            None => false,
        };
        if !still {
            proof {
                lemma_drain_off(cfg, tp, self@, level, rand, acc);
                self.lemma_new_msg_phase();
            }
            return MsgOut::Done;
        }
        self.set_reader(level, Ghost(Seq::empty()), 0);
        proof {
            assert(Seq::<u8>::empty() + rest =~= rest);
            lemma_with_reader2(old(self)@, level, Seq::empty(), rest);
            lemma_with_reader2(self@, level, Seq::empty(), rest);
            self.lemma_new_msg_phase();
        }
        if j == data.len() {
            proof {
                assert(rest =~= Seq::<u8>::empty());
                lemma_with_reader2(self@, level, Seq::empty(), Seq::empty());
                reveal(mach_f);
                theorem_hs_frame(Seq::empty(), ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand, acc);
            }
            return MsgOut::Done;
        }
        MsgOut::Next(j)
    }

    /// The framer's error on the decided message: the reader keeps every byte, the handshake fails.
    fn dec_fail(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        j: usize,
        Ghost(r1): Ghost<Seq<u8>>,
        e: u64,
        Ghost(rand): Ghost<Seq<u8>>,
        Ghost(acc): Ghost<Seq<SpecTlsEvent>>,
    )
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            r1 == spec_reader(old(self)@, level) + data@.subrange(i as int, j as int),
            r1.len() <= 5 + MAX_HS_BODY,
            i < j <= data@.len(),
            data@.len() <= MAX_TLS_FEED,
            rfc_next_message(r1, ty) == Err::<Option<nat>, u64>(e),
        ensures
            final(self).fixed_ok(),
            final(self).wf(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            drain_from(old(self).cfg@, old(self).local_tp@, old(self)@, level, data@, i as nat, rand, acc) == (
                final(self)@,
                Err::<Seq<SpecTlsEvent>, u64>(e),
            ),
    {
        let ghost rest = data@.skip(j as int);
        let n0 = match level {
            Level::Initial => self.n_i,
            _ => self.n_h,
        };
        proof {
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
            assert(r1 + rest =~= spec_reader(self@, level) + data@.skip(i as int));
            lemma_drain_err(self.cfg@, self.local_tp@, self@, level, ty, rand, acc, r1, rest, e);
        }
        self.set_reader(level, Ghost(r1 + rest), n0 + (data.len() - i));
        self.fail(e);
    }
}

// ---- twin-master begin

/// The HelloRetryRequest and the transcript restarted as message_hash(CH1) + HRR (RFC 8446 §4.4.1).
fn hrr_msgs_b(hash: &Sha256Stream, Ghost(m): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: (
    CapVec<u8>,
    Sha256Stream,
))
    requires
        hash.wf(),
        hash@ == m,
        old(b).n() >= 0x1000,
    ensures
        r.0.wf(),
        r.0@ == spec_hello_retry_request_bytes(seq![], SECP256R1),
        r.0@.len() == HRR_LEN,
        r.1.wf(),
        r.1@ == spec_message_hash(m) + r.0@,
        spec_message_hash(m).len() == 36,
        old(b).n() - final(b).n() <= 0x1000,
{
    proof {
        lemma_hrr_bytes_len();
    }
    let hrr = ser_hrr_b(Tracked(b));
    let th = snap_b(hash, Tracked(b));
    let mh = ser_36_b(HT_MESSAGE_HASH, &th, Tracked(b));
    assert(mh@ =~= spec_message_hash(m));
    tick(Tracked(b), 0x100);
    let mut h2 = Sha256Stream::new();
    let _ = h2.absorb_b(mh.as_slice(), Tracked(b));
    let _ = h2.absorb_b(hrr.as_slice(), Tracked(b));
    (hrr, h2)
}

impl<'a> ServerHandshake<'a> {
    /// A handshake in phase Start; the parsers' buffers are made here at their final size (the storage rule).
    pub fn new_b(cfg: &'a ServerConfig, local_tp: Vec<u8>, Tracked(b): Tracked<&mut Budget>) -> (r: ServerHandshake<'a>)
        requires
            cfg.wf(),
            local_tp@.len() <= 1024,
            old(b).n() >= 0x3_1000,
        ensures
            r.wf(),
            r@.phase is Start,
            r@.initial.len() == 0,
            r@.handshake.len() == 0,
            r@.transcript.len() == 0,
            r@.ch1 is None,
            r@ == crate::whole::hs_start(),
            r.cfg_view() == cfg@,
            r.tp_view() == local_tp@,
            old(b).n() - final(b).n() <= 0x3_1000,
    {
        // our transport parameters into an exact buffer: made and zero-filled (`len + 1`), the caller's `Vec` freed
        // (1), then copied (`len`)
        tick(Tracked(b), 1);
        let mut tp: CapVec<u8> = CapVec::with_slots_b(local_tp.len(), Tracked(b));
        tp.push_slice_b(local_tp.as_slice(), Tracked(b));
        let tp = tp.into_vec();
        assert(tp@ =~= local_tp@);
        // each parser's buffers, zero-filled at creation (`mem_len` bytes plus one), then the small machines
        tick(Tracked(b), 0x1_8001);
        let p1 = ChParser::new(true);
        tick(Tracked(b), 0x1_8001);
        let p2 = ChParser::new(false);
        tick(Tracked(b), 0x200);
        let r = ServerHandshake {
            cfg,
            local_tp: tp,
            phase: SpecPhase::Start,
            rd_i: Ghost(Seq::empty()),
            rd_h: Ghost(Seq::empty()),
            n_i: 0,
            n_h: 0,
            fr: Framer::new(),
            p1,
            p2,
            fin: FinTok::new(),
            hash: Sha256Stream::new(),
            tr: Ghost(Seq::empty()),
            ch1: Ghost(None),
            b1: Ghost(Seq::empty()),
            x1: Ghost(Seq::empty()),
            client_vd: [0u8; 32],
            err: 0,
        };
        proof {
            reveal(ServerHandshake::phase_ok);
            reveal(mach_f);
            assert(body_of(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
            assert(r.client_vd@ =~= zeros32());
            assert(r@ == crate::whole::hs_start()) by {
                assert(r@.initial =~= seq![] && r@.handshake =~= seq![] && r@.transcript =~= seq![] && r@.ch1_exts =~= seq![]);
            }
        }
        r
    }

    /// One message's bytes from `data[i..]` through the machines, until the framer decides or the data ends; a
    /// ClientHello's bytes then go into the transcript stream. The readers are the caller's to update.
    /// The bytes from `data[start..]` through the machines until the message is decided or the data ends.
    #[verifier::spinoff_prover]
    fn feed_loop_b(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        start: usize,
        Ghost(r0): Ghost<Seq<u8>>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (j: usize)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            r0 == spec_reader(old(self)@, level),
            old(self).mach_ok(r0),
            !hs_decided(old(self).fr@, ty),
            old(self).fr@ == hs_run(hs_init(), r0, ty),
            old(self).phase is HrrSent ==> old(self).hrr_ok(),
            start < data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(b).n() >= (C_STEP + 4) * (data@.len() - start) + 64,
        ensures
            final(self).fixed_ok(),
            start < j <= data@.len(),
            final(self)@ == old(self)@,
            final(self).phase == old(self).phase,
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).b1 == old(self).b1,
            final(self).tr == old(self).tr,
            final(self).hash == old(self).hash,
            final(self).phase is Start ==> final(self).p2 == old(self).p2,
            final(self).phase is HrrSent ==> final(self).hrr_ok(),
            final(self).mem_len() == old(self).mem_len(),
            final(self).mach_ok(r0 + data@.subrange(start as int, j as int)),
            hs_decided(final(self).fr@, ty) ==> !hs_decided(
                hs_run(hs_init(), (r0 + data@.subrange(start as int, j as int)).drop_last(), ty),
                ty,
            ),
            j < data@.len() ==> hs_decided(final(self).fr@, ty),
            old(b).n() - final(b).n() == C_STEP * (j - start),
    {
        let mut j = start;
        proof {
            assert(r0 + data@.subrange(start as int, start as int) =~= r0);
        }
        loop
            invariant_except_break
                j < data@.len(),
                !hs_decided(self.fr@, ty),
            invariant
                self.fixed_ok(),
                start <= j <= data@.len(),
                spec_expected(self.phase) == Some((level, ty)),
                self@ == old(self)@,
                self.n_i == old(self).n_i,
                self.n_h == old(self).n_h,
                self.cfg == old(self).cfg,
                self.local_tp == old(self).local_tp,
                self.b1 == old(self).b1,
                self.tr == old(self).tr,
                self.hash == old(self).hash,
                self.phase is Start ==> self.p2 == old(self).p2,
                self.phase is HrrSent ==> self.hrr_ok(),
                self.mem_len() == old(self).mem_len(),
                r0 == spec_reader(old(self)@, level),
                self.mach_ok(r0 + data@.subrange(start as int, j as int)),
                j > start && hs_decided(self.fr@, ty) ==> !hs_decided(
                    hs_run(hs_init(), (r0 + data@.subrange(start as int, j as int)).drop_last(), ty),
                    ty,
                ),
                old(b).n() >= (C_STEP + 4) * (data@.len() - start) + 64,
                old(b).n() - b.n() == C_STEP * (j - start),
            ensures
                start < j <= data@.len(),
                j < data@.len() ==> hs_decided(self.fr@, ty),
            decreases data@.len() - j,
        {
            let ghost r = r0 + data@.subrange(start as int, j as int);
            proof {
                lemma_room(old(b).n() - b.n(), j as int, start as int, data@.len() as int);
            }
            tick(Tracked(b), C_STEP);
            let x = data[j];
            proof {
                self.lemma_mach_fr(r, level, ty);
            }
            let ghost fr0 = self.fr@;
            self.step_byte(level, ty, x, Ghost(r));
            j += 1;
            proof {
                assert(r0 + data@.subrange(start as int, j as int) =~= r.push(x));
                assert(r.push(x).drop_last() =~= r);
                self.lemma_mach_fr(r.push(x), level, ty);
                assert(hs_run(hs_init(), r.push(x).drop_last(), ty) == fr0);
            }
            if j == data.len() || self.fr.decided(ty) {
                break;
            }
        }
        j
    }

    fn feed_b(&mut self, level: Level, ty: u8, data: &[u8], i: usize, Tracked(b): Tracked<&mut Budget>) -> (j: usize)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(old(self).rd_i@, old(self).rd_h@, false),
            old(self)@.transcript.len() <= 0x1000,
            i < data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(b).n() >= (C_STEP + 4) * (data@.len() - i) + 64,
        ensures
            final(self).fixed_ok(),
            i < j <= data@.len(),
            final(self)@ == old(self)@,
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            ({
                let s2 = spec_with_reader(old(self)@, level, spec_reader(old(self)@, level) + data@.subrange(
                    i as int,
                    j as int,
                ));
                final(self).phase_ok(s2.initial, s2.handshake, hs_decided(final(self).fr@, ty))
            }),
            !hs_decided(final(self).fr@, ty) ==> j == data@.len(),
            old(b).n() - final(b).n() <= (C_STEP + 4) * (j - i) + 64,
    {
        let ghost r0 = spec_reader(self@, level);
        let ghost o = *self;
        let start = i;
        proof {
            reveal(ServerHandshake::phase_ok);
            self.lemma_mach_fr(r0, level, ty);
        }
        let j = self.feed_loop_b(level, ty, data, i, Ghost(r0), Tracked(b));
        let seg = slice_subrange(data, start, j);
        let ghost r1 = r0 + data@.subrange(start as int, j as int);
        assert(seg@ =~= data@.subrange(start as int, j as int));
        proof {
            lemma_room2(old(b).n() - b.n(), j as int, start as int, data@.len() as int);
            self.lemma_mach_fr(r1, level, ty);
        }
        let ghost h0 = self.hash@;
        match self.phase {
            SpecPhase::Start | SpecPhase::HrrSent => {
                proof {
                    reveal(ServerHandshake::phase_ok);
                    reveal(ServerHandshake::hrr_ok);
                    o.lemma_mach_fr(r0, level, ty);
                    lemma_fr_open(r0, ty);
                }
                let _ = self.hash.absorb_b(seg, Tracked(b));
            },
            _ => {},
        }
        proof {
            reveal(ServerHandshake::phase_ok);
            let s2 = spec_with_reader(old(self)@, level, r1);
            lemma_with_reader2(old(self)@, level, r0, r1);
            assert(r1.len() > 0);
            if self.phase is HrrSent {
                assert(self.hash@ == h0 + seg@);
                assert(h0 == self.tr@ + r0);
                assert((self.tr@ + r0) + seg@ =~= self.tr@ + r1);
            }
            if self.phase is Start {
                assert(self.hash@ == r0 + seg@);
            }
            assert(dec_ok(r1, ty, hs_decided(self.fr@, ty)));
            if self.phase is WaitFinished {
                assert(level is Handshake);
                assert(s2.handshake == r1);
            } else {
                assert(level is Initial);
                assert(s2.initial == r1);
                assert(s2.handshake == old(self)@.handshake);
            }
        }
        j
    }

}

impl<'a> ServerHandshake<'a> {
    /// The client Finished `m`: its verify_data against the one the flight computed.
    fn fin_done_b(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is WaitFinished,
            m.len() >= 4,
            old(self).fin@ == fin_run(fin_init(), m.skip(4)),
            old(evs).wf(),
            old(evs)@.len() < old(evs).cap(),
            old(b).n() >= 64,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es,
            },
            old(b).n() - final(b).n() <= 64,
    {
        proof {
            theorem_finished(m.skip(4));
        }
        let vd = match self.fin.result() {
            None => return Err(ALERT_DECODE_ERROR),
            Some(v) => v,
        };
        tick(Tracked(b), 40);
        if !ct_eq32(&vd, &self.client_vd) {
            return Err(ALERT_DECRYPT_ERROR);
        }
        self.phase = SpecPhase::Complete;
        self.client_vd = [0u8; 32];
        assert(self.client_vd@ =~= zeros32());
        let ghost v0 = evs@;
        evs.push(TlsEvent::Complete);
        proof {
            lemma_evs_push(v0, TlsEvent::Complete);
        }
        Ok(())
    }
}

impl<'a> ServerHandshake<'a> {
    /// The flight for `ch` (the ClientHello whose body ends `t0`, the stream's bytes), from the parser's verdict `o`.
    /// A ClientHello's `Proceed` (`rfc_negotiate`'s choice): the flight.
    #[verifier::spinoff_prover]
    fn proceed_ch_b(
        &mut self,
        Ghost(ch): Ghost<SpecClientHello>,
        Ghost(body): Ghost<Seq<u8>>,
        Ghost(pv): Ghost<ChS>,
        h: bool,
        o: &ChOut,
        chain: usize,
        scheme: u16,
        share: usize,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start || old(self).phase is HrrSent,
            old(self).hash@.len() <= 0x2_0000,
            rfc_negotiate(ch, old(self).cfg@, h) == Ok::<Choice, u64>(Choice::Proceed { chain, scheme, share }),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(pv),
            ch_result(pv) == Ok::<SpecClientHello, u64>(ch),
            ch.key_shares matches Some(ks) ==> ch_ks_cnt(pv) == ks.len() && ch_ks_sec(pv) == scan_share(ks, 0),
            ch.key_shares is None ==> ch_ks_cnt(pv) == 0,
            ch_result(old(self).p1@) is Ok,
            ch_kept(old(self).p1@).transport_params == ch.transport_params,
            old(evs).wf(),
            old(evs)@.len() + 5 <= old(evs).cap(),
            old(b).n() >= x_flight(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_flight_err(old(self).cfg@, old(self).local_tp@, old(self).hash@, ch, chain as nat, scheme, share as nat, rand@, e),
            match spec_flight(
                old(self).cfg@,
                old(self).local_tp@,
                old(self).hash@,
                ch,
                chain as nat,
                scheme,
                share as nat,
                rand@,
            ) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok(f) => r is Ok && final(self)@ == SpecServerHs {
                    phase: SpecPhase::WaitFinished,
                    transcript: seq![],
                    ch1: None,
                    client_vd: f.client_vd,
                    ..old(self)@
                } && evs_view(final(evs)@) == evs_view(old(evs)@) + f.events && final(self).new_msg_ok(),
            },
            old(b).n() - final(b).n() <= x_flight(),
    {
        proof {
            self.cfg.lemma_caps();
            reveal(rfc_negotiate);
            theorem_proceed_facts(ch, self.cfg@, h);
            lemma_ch_sid(body);
            assert(ch.legacy_session_id =~= Seq::<u8>::empty());
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        self.proceed_b(Ghost(ch), o, chain, scheme, share, rand, evs, Tracked(b))
    }

    fn proceed_b(
        &mut self,
        Ghost(ch): Ghost<SpecClientHello>,
        o: &ChOut,
        chain: usize,
        scheme: u16,
        share: usize,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start || old(self).phase is HrrSent,
            old(self).hash@.len() <= 0x2_0000,
            flight_ch_ok(old(self).cfg@, ch, chain as nat, scheme, share as nat),
            o.share_ok ==> o.share@ == ch_peer(ch, share as nat),
            !o.share_ok ==> ch_peer(ch, share as nat).len() != 65,
            ch_result(old(self).p1@) is Ok,
            ch_kept(old(self).p1@).transport_params == ch.transport_params,
            old(evs).wf(),
            old(evs)@.len() + 5 <= old(evs).cap(),
            old(b).n() >= x_flight(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_flight_err(old(self).cfg@, old(self).local_tp@, old(self).hash@, ch, chain as nat, scheme, share as nat, rand@, e),
            match spec_flight(
                old(self).cfg@,
                old(self).local_tp@,
                old(self).hash@,
                ch,
                chain as nat,
                scheme,
                share as nat,
                rand@,
            ) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok(f) => r is Ok && final(self)@ == SpecServerHs {
                    phase: SpecPhase::WaitFinished,
                    transcript: seq![],
                    ch1: None,
                    client_vd: f.client_vd,
                    ..old(self)@
                } && evs_view(final(evs)@) == evs_view(old(evs)@) + f.events && final(self).new_msg_ok(),
            },
            old(b).n() - final(b).n() <= x_flight(),
    {
        let none: [u8; 0] = [];
        let peer: &[u8] = if o.share_ok {
            o.share.as_slice()
        } else {
            none.as_slice()
        };
        let peer_tp = self.p1.kept().tp();
        assert(MAX_HS_BODY == 0x1_0000) by (compute);
        let r = build_flight_s_b(
            self.cfg,
            self.local_tp.as_slice(),
            &mut self.hash,
            Ghost(ch),
            peer,
            peer_tp,
            chain,
            scheme,
            share,
            rand,
            evs,
            Tracked(b),
        );
        match r {
            Err(e) => Err(e),
            Ok(vd) => {
                self.phase = SpecPhase::WaitFinished;
                self.client_vd = vd;
                self.tr = Ghost(Seq::empty());
                self.ch1 = Ghost(None);
                self.fr = Framer::new();
                self.fin = FinTok::new();
                proof {
                    reveal(ServerHandshake::new_msg_ok);
                    reveal(ServerHandshake::phase_ok);
                    reveal(mach_f);
                }
                Ok(())
            },
        }
    }

    /// CH1 refused by negotiation's Retry: the HelloRetryRequest, and the transcript restarted as
    /// message_hash(CH1) and the HelloRetryRequest (RFC 8446 §4.4.1).
    #[verifier::spinoff_prover]
    fn hrr_b(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).fixed_ok(),
            old(self).phase is Start,
            old(self).hash@ == m,
            m.len() >= 4,
            m.len() <= 4 + MAX_HS_BODY,
            old(self).p1@ == ch_run(old(self).tab(), ch_init(None), m.skip(4)),
            rfc_client_hello(m.skip(4)) == Ok::<SpecClientHello, u64>(ch),
            old(self).p2.fresh(),
            old(self).p2@ == ch_init(None),
            old(evs).wf(),
            old(evs)@.len() < old(evs).cap(),
            old(b).n() >= 0x1000,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            ({
                let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                &&& final(self)@ == SpecServerHs {
                    phase: SpecPhase::HrrSent,
                    transcript: spec_message_hash(m) + hrr,
                    ch1: Some(ch),
                    ch1_exts: spec_ch_exts(m.skip(4)),
                    ..old(self)@
                }
                &&& evs_view(final(evs)@) == evs_view(old(evs)@) + seq![
                    SpecTlsEvent::Send { level: Level::Initial, data: hrr },
                ]
            }),
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            final(evs)@.len() == old(evs)@.len() + 1,
            final(self).fr@ == hs_init(),
            final(self).hrr_ok(),
            final(self).hash@ == final(self).tr@,
            final(self).p2@ == ch_init(Some(ch_kept(final(self).p1@))),
            final(self).p2.count() == 0,
            final(self).new_msg_ok(),
            old(b).n() - final(b).n() <= 0x1000,
    {
        proof {
            lemma_ch_sid(m.skip(4));
            assert(ch.legacy_session_id =~= Seq::<u8>::empty());
            theorem_ch(self.tab(), m.skip(4));
        }
        let (hrr, h2) = hrr_msgs_b(&self.hash, Ghost(m), Tracked(b));
        self.hash = h2;
        self.tr = Ghost(spec_message_hash(m) + hrr@);
        self.ch1 = Ghost(Some(ch));
        self.b1 = Ghost(m.skip(4));
        self.x1 = Ghost(spec_ch_exts(m.skip(4)));
        self.phase = SpecPhase::HrrSent;
        self.p2.arm(Ghost(ch_kept(self.p1@)));
        self.fr = Framer::new();
        let ghost v0 = evs@;
        let e = TlsEvent::Send { level: Level::Initial, data: hrr.into_vec() };
        let ghost eg = e;
        evs.push(e);
        proof {
            lemma_evs_push(v0, eg);
            self.lemma_hrr_new();
        }
    }
}

impl<'a> ServerHandshake<'a> {
    /// Negotiation from the parser's summaries `o` of the ClientHello `ch` (`body`, run from `ch1`'s kept view into
    /// `pv`), with the facts about `pv` the flight needs (split out of `ch1_nego_b` and `ch2_nego_b` for rlimit).
    #[verifier::spinoff_prover]
    fn nego_b(
        &self,
        h: bool,
        Ghost(pv): Ghost<ChS>,
        Ghost(ch1): Ghost<Option<ChKeptView>>,
        Ghost(body): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        o: &ChOut,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<Choice, u64>)
        requires
            self.fixed_ok(),
            pv == ch_run(self.tab(), ch_init(ch1), body),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(pv),
            old(b).n() >= 16 + 3 * MAX_CHAINS,
        ensures
            r matches Ok(c) ==> rfc_negotiate(ch, self.cfg@, h) == Ok::<Choice, u64>(c),
            r matches Err(e) ==> allowed_negotiate_err(ch, self.cfg@, h, e),
            ch_result(pv) == Ok::<SpecClientHello, u64>(ch),
            ch.key_shares matches Some(ks) ==> ch_ks_cnt(pv) == ks.len() && ch_ks_sec(pv) == scan_share(ks, 0),
            ch.key_shares is None ==> ch_ks_cnt(pv) == 0,
            ch1 is None ==> ch_kept(pv).transport_params == ch.transport_params,
            old(b).n() - final(b).n() <= 16 + 3 * MAX_CHAINS,
    {
        hide(rfc_negotiate);
        hide(rfc_client_hello);
        proof {
            self.lemma_ch_sums(pv, ch1, body, ch, o);
        }
        tick(Tracked(b), 16);
        let r = negotiate_ch_b(self.cfg, h, o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt, o.ks_sec,
            Ghost(ch), Tracked(b));
        r
    }

    /// The ClientHello `m` in phase Start: the parser's verdict, negotiation, then the HelloRetryRequest or the flight.
    #[verifier::spinoff_prover]
    fn ch1_done_b(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start,
            old(self).hash@ == m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            old(self).p1@ == ch_run(old(self).tab(), ch_init(None), m.skip(4)),
            old(self).p2.fresh(),
            old(self).p2@ == ch_init(None),
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() == 0,
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
            old(b).n() - final(b).n() <= x_step(),
    {
        hide(rfc_negotiate);
        hide(spec_step);
        hide(rfc_client_hello);
        hide(spec_hello_retry_request_bytes);
        hide(spec_message_hash);
        let ghost tab = self.tab();
        let ghost body = m.skip(4);
        proof {
            theorem_ch_any(tab, None, body);
            lemma_step_ch1(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        proof {
            lemma_ch_run_ch1(tab, ch_init(None), body);
        }
        let o = self.p1.finish(None);
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        self.ch1_nego_b(Ghost(m), Ghost(ch), Ghost(body), &o, rand, evs, Tracked(b))
    }

    /// CH1 parsed: negotiation, then the HelloRetryRequest or the flight.
    #[verifier::spinoff_prover]
    fn ch1_nego_b(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        Ghost(body): Ghost<Seq<u8>>,
        o: &ChOut,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start,
            old(self).hash@ == m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            old(self).p1@ == ch_run(old(self).tab(), ch_init(None), m.skip(4)),
            body == m.skip(4),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(old(self).p1@),
            old(self).p2.fresh(),
            old(self).p2@ == ch_init(None),
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() == 0,
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
            old(b).n() - final(b).n() <= x_step(),
    {
        hide(rfc_negotiate);
        hide(spec_step);
        hide(rfc_client_hello);
        hide(spec_hello_retry_request_bytes);
        hide(spec_message_hash);
        proof {
            lemma_step_ch1(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        proof {
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        let c = match self.nego_b(false, Ghost(self.p1@), Ghost(None), Ghost(body), Ghost(ch), o, Tracked(b)) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            Choice::Retry => {
                self.hrr_b(Ghost(m), Ghost(ch), evs, Tracked(b));
                Ok(())
            },
            Choice::Proceed { chain, scheme, share } => self.proceed_ch_b(
                Ghost(ch),
                Ghost(body),
                Ghost(self.p1@),
                false,
                o,
                chain,
                scheme,
                share,
                rand,
                evs,
                Tracked(b),
            ),
        }
    }

    /// ClientHello2 `m` (phase HrrSent): its verdict, the compare against CH1, negotiation, then the flight.
    #[verifier::spinoff_prover]
    fn ch2_done_b(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is HrrSent,
            old(self).hrr_ok(),
            old(self).hash@ == old(self).tr@ + m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            old(self).p2@ == ch_run(old(self).tab(), ch_init(Some(ch_kept(old(self).p1@))), m.skip(4)),
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() <= 1,
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
            old(b).n() - final(b).n() <= x_step(),
    {
        hide(rfc_negotiate);
        hide(spec_step);
        hide(rfc_client_hello);
        hide(spec_hello_retry_request_bytes);
        hide(spec_message_hash);
        let ghost tab = self.tab();
        let ghost body = m.skip(4);
        let ghost b1 = self.b1@;
        proof {
            self.lemma_ch2_facts(m);
            lemma_step_ch2(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        proof {
            lemma_ch_run_ch1(tab, ch_init(Some(ch_kept(self.p1@))), body);
        }
        let o = self.p2.finish(Some(self.p1.kept()));
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        let ghost c1 = rfc_client_hello(b1)->Ok_0;
        if let Err(e) = ch2_check(o.cmp, Ghost(c1), Ghost(self@.ch1_exts), Ghost(ch), Ghost(spec_ch_exts(body))) {
            return Err(e);
        }
        proof {
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        self.ch2_nego_b(Ghost(m), Ghost(ch), Ghost(body), &o, rand, evs, Tracked(b))
    }

    /// CH2, the same as CH1 but for its key shares: the negotiation and the flight.
    #[verifier::spinoff_prover]
    fn ch2_nego_b(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        Ghost(body): Ghost<Seq<u8>>,
        o: &ChOut,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is HrrSent,
            old(self).hash@.len() <= 0x2_0000,
            body == m.skip(4),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            old(self)@.ch1 matches Some(c1) && spec_ch2_same(c1, old(self)@.ch1_exts, ch, spec_ch_exts(body)),
            old(self).hash@ == old(self)@.transcript + m,
            old(self).p2@ == ch_run(old(self).tab(), ch_init(Some(ch_kept(old(self).p1@))), body),
            o.ok(old(self).p2@),
            ch_result(old(self).p1@) is Ok,
            ch_kept(old(self).p1@).transport_params == ch.transport_params,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() <= 1,
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match ch2_out(old(self).cfg@, old(self).local_tp@, old(self)@, ch, old(self).hash@, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
            old(b).n() - final(b).n() <= x_step(),
    {
        hide(rfc_negotiate);
        hide(rfc_client_hello);
        reveal(ch2_out);
        proof {
            lemma_step_ch2(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        let ghost k1 = Some(ch_kept(self.p1@));
        let c = match self.nego_b(true, Ghost(self.p2@), Ghost(k1), Ghost(body), Ghost(ch), o, Tracked(b)) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            // unreachable (negotiate::theorem_no_second_hrr)
            Choice::Retry => Err(ALERT_ILLEGAL_PARAMETER),
            Choice::Proceed { chain, scheme, share } => self.proceed_ch_b(
                Ghost(ch),
                Ghost(body),
                Ghost(self.p2@),
                true,
                o,
                chain,
                scheme,
                share,
                rand,
                evs,
                Tracked(b),
            ),
        }
    }

    /// The message `m` at `level`, decided by its last byte, stepped (`spec_step`).
    #[verifier::spinoff_prover]
    fn complete_b(
        &mut self,
        level: Level,
        ty: u8,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(
                if level is Initial { m } else { old(self).rd_i@ },
                if level is Handshake { m } else { old(self).rd_h@ },
                true,
            ),
            rfc_next_message(m, ty) == Ok::<Option<nat>, u64>(Some(m.len())),
            old(self)@.transcript.len() <= 0x1000,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(self).phase is Start ==> old(evs)@.len() == 0,
            old(self).phase is HrrSent ==> old(evs)@.len() <= 1,
            old(self).phase is WaitFinished ==> old(evs)@.len() == 0,
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok() && (final(self).phase is HrrSent ==> final(evs)@.len() <= 1),
            },
            old(b).n() - final(b).n() <= x_step(),
    {
        reveal(ServerHandshake::phase_ok);
        reveal(mach_f);
        proof {
            theorem_hs_frame(m, ty);
        }
        match self.phase {
            SpecPhase::WaitFinished => {
                let r = self.fin_done_b(Ghost(m), rand, evs, Tracked(b));
                proof {
                    reveal(ServerHandshake::new_msg_ok);
                }
                r
            },
            SpecPhase::Start => self.ch1_done_b(Ghost(m), rand, evs, Tracked(b)),
            _ => self.ch2_done_b(Ghost(m), rand, evs, Tracked(b)),
        }
    }
}

impl<'a> ServerHandshake<'a> {
    /// Feeds CRYPTO data received at `level`; the events come back by move, in an exact buffer of `EV_CAP` slots, and
    /// only when the call succeeds (a failure is final: `Failed` repeats its first error). Exact: the outcome is
    /// `spec_on_crypto`'s.
    pub fn on_crypto_cv_b(
        &mut self,
        level: Level,
        data: &[u8],
        rand: &[u8; TLS_RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Result<(), u64>, CapVec<TlsEvent>))
        requires
            old(self).wf(),
            data@.len() <= MAX_TLS_FEED,
            old(b).n() >= crate::api::x_tls_on_crypto(data@.len() as nat),
        ensures
            final(self).wf(),
            r.1.wf(),
            r.1@.len() <= EV_CAP,
            final(self).cfg_view() == old(self).cfg_view(),
            final(self).tp_view() == old(self).tp_view(),
            final(self).mem_len() == old(self).mem_len(),
            ({
                let (s2, res) = spec_on_crypto(
                    old(self).cfg_view(),
                    old(self).tp_view(),
                    old(self)@,
                    level,
                    data@,
                    rand@,
                );
                &&& final(self)@ == s2
                &&& res matches Err(e) ==> r.0 == Err::<(), u64>(e) && r.1@.len() == 0
                &&& res matches Ok(evs) ==> r.0 is Ok && evs_view(r.1@) == evs
            }),
            r.0 matches Err(e) ==> crate::api::allowed_tls_err(old(self).cfg_view(), old(self).tp_view(), old(self)@, level, data@, rand@, e),
            old(b).n() - final(b).n() <= crate::api::x_tls_on_crypto(data@.len() as nat),
    {
        hide(spec_step);
        reveal(ServerHandshake::phase_ok);
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost s0 = self@;
        proof {
            crate::api::lemma_tls_cost_values();
            theorem_reader_bound(cfg, tp, s0, level, data@, rand@);
        }
        tick(Tracked(b), (EV_CAP + 1) as u64);
        let mut evs: CapVec<TlsEvent> = CapVec::new(EV_CAP);
        if let SpecPhase::Failed = self.phase {
            return (Err(self.err), evs);
        }
        let exp = expected(&self.phase);
        let ok_level = match exp {
            Some((l, _)) => same_level(l, level),
            None => false,
        };
        if data.len() > 0 && !ok_level {
            self.fail(ALERT_UNEXPECTED_MESSAGE);
            return (Err(ALERT_UNEXPECTED_MESSAGE), evs);
        }
        if data.len() == 0 {
            proof {
                lemma_with_reader2(s0, level, spec_reader(s0, level), spec_reader(s0, level));
                assert(spec_reader(s0, level) + data@ =~= spec_reader(s0, level));
                assert(spec_with_reader(s0, level, spec_reader(s0, level)) == s0);
                if ok_level {
                    let ty = exp->Some_0.1;
                    reveal(mach_f);
                    theorem_hs_frame(spec_reader(s0, level), ty);
                    lemma_drain_none(cfg, tp, s0, level, ty, rand@, seq![]);
                } else {
                    lemma_drain_off(cfg, tp, s0, level, rand@, seq![]);
                }
                assert(evs_view(evs@) =~= Seq::<SpecTlsEvent>::empty());
            }
            return (Ok(()), evs);
        }
        let ty = match exp {
            Some((_, t)) => t,
            None => {
                return (Ok(()), evs);
            },
        };
        let ghost target = spec_on_crypto(cfg, tp, s0, level, data@, rand@);
        let ghost rank0 = spec_rank(s0.phase);
        let ghost mut done: nat = 0;
        let mut i: usize = 0;
        proof {
            assert(data@.skip(0) =~= data@);
            assert(evs_view(evs@) =~= Seq::<SpecTlsEvent>::empty());
        }
        loop
            invariant
                self.fixed_ok(),
                self.n_i == self.rd_i@.len(),
                self.n_h == self.rd_h@.len(),
                self.cfg@ == cfg,
                self.local_tp@ == tp,
                self.cfg == old(self).cfg,
                self.local_tp == old(self).local_tp,
                self.mem_len() == old(self).mem_len(),
                cfg == old(self).cfg_view(),
                tp == old(self).tp_view(),
                target == spec_on_crypto(cfg, tp, s0, level, data@, rand@),
                s0 == old(self)@,
                spec_readers_ok(target.0),
                i < data@.len(),
                data@.len() <= MAX_TLS_FEED,
                spec_expected(self.phase) == Some((level, ty)),
                self.phase_ok(self.rd_i@, self.rd_h@, false),
                drain_from(cfg, tp, self@, level, data@, i as nat, rand@, evs_view(evs@)) == target,
                evs.wf(),
                evs.cap() == EV_CAP,
                evs_room(self.phase, evs@.len()),
                rank0 == spec_rank(s0.phase),
                done + spec_rank(self.phase) <= rank0,
                level is Initial ==> spec_rank(self.phase) >= 2 && rank0 <= 3,
                level is Handshake ==> rank0 == 1 && done == 0,
                old(b).n() >= crate::api::x_tls_on_crypto(data@.len() as nat),
                old(b).n() - b.n() <= 0x80 + (C_STEP + 4) * i + done * (x_step() + 0x100),
            decreases data@.len() - i,
        {
            proof {
                lemma_msg_room(old(b).n() - b.n(), i as int, data@.len() as int, done);
            }
            let ghost spent0 = old(b).n() - b.n();
            match self.msg_b(level, ty, data, i, rand, &mut evs, Tracked(b)) {
                MsgOut::Failed(e) => {
                    proof {
                        lemma_msg_done_cost(spent0, old(b).n() - b.n(), i as int, data@.len() as int, done);
                    }
                    return (Err(e), no_events());
                },
                MsgOut::Done => {
                    proof {
                        self.lemma_wf_back();
                        theorem_events_bound(cfg, tp, s0, level, data@, rand@);
                        lemma_msg_done_cost(spent0, old(b).n() - b.n(), i as int, data@.len() as int, done);
                    }
                    return (Ok(()), evs);
                },
                MsgOut::Next(j) => {
                    proof {
                        lemma_msg_next_cost(spent0, old(b).n() - b.n(), i as int, j as int, done);
                        done = done + 1;
                    }
                    i = j;
                },
            }
        }
    }

    /// One message, or the data's end: the bytes from `data[i..]` through the machines, then the message's step, or
    /// the leftover bytes into the reader.
    #[verifier::spinoff_prover]
    fn msg_b(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(old(self).rd_i@, old(self).rd_h@, false),
            i < data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            evs_room(old(self).phase, old(evs)@.len()),
            old(b).n() >= (C_STEP + 4) * (data@.len() - i) + x_step() + 0x100,
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(evs).wf(),
            final(evs).cap() == EV_CAP,
            ({
                let d0 = drain_from(
                    old(self).cfg@,
                    old(self).local_tp@,
                    old(self)@,
                    level,
                    data@,
                    i as nat,
                    rand@,
                    evs_view(old(evs)@),
                );
                match r {
                    MsgOut::Failed(e) => d0 == (final(self)@, Err::<Seq<SpecTlsEvent>, u64>(e)) && final(self).wf(),
                    MsgOut::Done => d0 == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(evs_view(final(evs)@)))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(j) => {
                        &&& i < j < data@.len()
                        &&& d0 == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            j as nat,
                            rand@,
                            evs_view(final(evs)@),
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, final(evs)@.len())
                        &&& spec_rank(final(self).phase) < spec_rank(old(self).phase)
                    },
                }
            }),
            r matches MsgOut::Next(j) ==> old(b).n() - final(b).n() <= (C_STEP + 4) * (j - i) + x_step() + 0x100,
            old(b).n() - final(b).n() <= (C_STEP + 4) * (data@.len() - i) + x_step() + 0x100,
    {
        hide(spec_step);
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost r0 = spec_reader(self@, level);
        proof {
            self.lemma_phase_facts(level, ty, r0, false);
            lemma_fr_open(r0, ty);
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        let ghost b0: int = b.n() as int;
        let j = self.feed_b(level, ty, data, i, Tracked(b));
        let ghost r1 = r0 + data@.subrange(i as int, j as int);
        proof {
            lemma_feed_left(b0, b.n() as int, i as int, j as int, data@.len() as int);
        }
        if !self.fr.decided(ty) {
            let n0 = match level {
                Level::Initial => self.n_i,
                _ => self.n_h,
            };
            let ghost o = *self;
            self.set_reader(level, Ghost(r1), n0 + (j - i));
            proof {
                self.lemma_phase_frame(&o, if level is Initial { r1 } else { o.rd_i@ }, if level is Handshake { r1 } else { o.rd_h@ }, false);
                self.lemma_phase_facts(level, ty, r1, false);
                assert(data@.skip(j as int) =~= Seq::<u8>::empty());
                assert(r1 + data@.skip(j as int) =~= r0 + data@.skip(i as int));
                lemma_with_reader2(o@, level, r1, r1);
                theorem_hs_frame(r1, ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand@, evs_view(evs@));
            }
            return MsgOut::Done;
        }
        let ghost b1: int = b.n() as int;
        let r = self.msg_dec_b(level, ty, data, i, j, Ghost(r1), rand, evs, Tracked(b));
        proof {
            lemma_feed_total(b0, b1, b.n() as int, i as int, j as int, data@.len() as int);
        }
        r
    }

    /// The message decided by `data[j - 1]` (its bytes `r1`): the framer's verdict, then its step.
    #[verifier::spinoff_prover]
    fn msg_dec_b(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        j: usize,
        Ghost(r1): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(
                if level is Initial { r1 } else { old(self).rd_i@ },
                if level is Handshake { r1 } else { old(self).rd_h@ },
                true,
            ),
            hs_decided(old(self).fr@, ty),
            r1 == spec_reader(old(self)@, level) + data@.subrange(i as int, j as int),
            i < j <= data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            evs_room(old(self).phase, old(evs)@.len()),
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(evs).wf(),
            final(evs).cap() == EV_CAP,
            ({
                let d0 = drain_from(
                    old(self).cfg@,
                    old(self).local_tp@,
                    old(self)@,
                    level,
                    data@,
                    i as nat,
                    rand@,
                    evs_view(old(evs)@),
                );
                match r {
                    MsgOut::Failed(e) => d0 == (final(self)@, Err::<Seq<SpecTlsEvent>, u64>(e)) && final(self).wf(),
                    MsgOut::Done => d0 == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(evs_view(final(evs)@)))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(k) => {
                        &&& k == j && j < data@.len()
                        &&& d0 == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            k as nat,
                            rand@,
                            evs_view(final(evs)@),
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, final(evs)@.len())
                        &&& spec_rank(final(self).phase) < spec_rank(old(self).phase)
                    },
                }
            }),
            old(b).n() - final(b).n() <= x_step(),
    {
        proof {
            self.lemma_dec_msg(level, ty, r1);
        }
        match self.fr.read(ty) {
            Err(e) => {
                self.dec_fail(level, ty, data, i, j, Ghost(r1), e, Ghost(rand@), Ghost(evs_view(evs@)));
                MsgOut::Failed(e)
            },
            Ok(_) => self.step_msg_b(level, ty, data, i, j, Ghost(r1), rand, evs, Tracked(b)),
        }
    }

    /// The decided message `r1` (`data[i..j]` completes it) stepped; `data[j..]` becomes the reader.
    #[verifier::spinoff_prover]
    fn step_msg_b(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        j: usize,
        Ghost(r1): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(
                if level is Initial { r1 } else { old(self).rd_i@ },
                if level is Handshake { r1 } else { old(self).rd_h@ },
                true,
            ),
            hs_decided(old(self).fr@, ty),
            rfc_next_message(r1, ty) == Ok::<Option<nat>, u64>(Some(r1.len())),
            old(self)@.transcript.len() <= 0x1000,
            level is Initial ==> old(self).rd_h@.len() == 0,
            r1 == spec_reader(old(self)@, level) + data@.subrange(i as int, j as int),
            i < j <= data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            evs_room(old(self).phase, old(evs)@.len()),
            old(b).n() >= x_step(),
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(evs).wf(),
            final(evs).cap() == EV_CAP,
            ({
                let d0 = drain_from(
                    old(self).cfg@,
                    old(self).local_tp@,
                    old(self)@,
                    level,
                    data@,
                    i as nat,
                    rand@,
                    evs_view(old(evs)@),
                );
                match r {
                    MsgOut::Failed(e) => d0 == (final(self)@, Err::<Seq<SpecTlsEvent>, u64>(e)) && final(self).wf(),
                    MsgOut::Done => d0 == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(evs_view(final(evs)@)))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(k) => {
                        &&& k == j && j < data@.len()
                        &&& d0 == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            k as nat,
                            rand@,
                            evs_view(final(evs)@),
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, final(evs)@.len())
                        &&& spec_rank(final(self).phase) < spec_rank(old(self).phase)
                    },
                }
            }),
            old(b).n() - final(b).n() <= x_step(),
    {
        hide(spec_step);
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost rest = data@.skip(j as int);
        let ghost o = *self;
        proof {
            assert(r1 + rest =~= spec_reader(self@, level) + data@.skip(i as int));
            lemma_drain_msg(cfg, tp, self@, level, ty, rand@, evs_view(evs@), r1, rest);
        }
        self.set_reader(level, Ghost(rest), data.len() - j);
        proof {
            self.lemma_phase_frame(&o, if level is Initial { r1 } else { o.rd_i@ }, if level is Handshake { r1 } else { o.rd_h@ }, true);
            lemma_with_reader2(o@, level, r1, rest);
            lemma_step_facts(cfg, tp, self@, r1, rand@);
        }
        match self.complete_b(level, ty, Ghost(r1), rand, evs, Tracked(b)) {
            Err(e) => {
                self.fail(e);
                return MsgOut::Failed(e);
            },
            Ok(()) => {},
        }
        self.msg_next(level, ty, data, j, Ghost(rand@), Ghost(evs_view(evs@)), Ghost(evs@.len()))
    }
}

// ---- twin-master end

// ---- twin begin (generated by tools/tls_twin.py from the master above; do not edit)
/// The HelloRetryRequest and the transcript restarted as message_hash(CH1) + HRR (RFC 8446 §4.4.1).
fn hrr_msgs(hash: &Sha256Stream, Ghost(m): Ghost<Seq<u8>>) -> (r: (
    CapVec<u8>,
    Sha256Stream,
))
    requires
        hash.wf(),
        hash@ == m,
    ensures
        r.0.wf(),
        r.0@ == spec_hello_retry_request_bytes(seq![], SECP256R1),
        r.0@.len() == HRR_LEN,
        r.1.wf(),
        r.1@ == spec_message_hash(m) + r.0@,
        spec_message_hash(m).len() == 36,
{
    proof {
        lemma_hrr_bytes_len();
    }
    let hrr = ser_hrr();
    let th = snap(hash);
    let mh = ser_36(HT_MESSAGE_HASH, &th);
    assert(mh@ =~= spec_message_hash(m));
    let mut h2 = Sha256Stream::new();
    let _ = h2.absorb(mh.as_slice());
    let _ = h2.absorb(hrr.as_slice());
    (hrr, h2)
}

impl<'a> ServerHandshake<'a> {
    /// A handshake in phase Start; the parsers' buffers are made here at their final size (the storage rule).
    pub fn new(cfg: &'a ServerConfig, local_tp: Vec<u8>) -> (r: ServerHandshake<'a>)
        requires
            cfg.wf(),
            local_tp@.len() <= 1024,
        ensures
            r.wf(),
            r@.phase is Start,
            r@.initial.len() == 0,
            r@.handshake.len() == 0,
            r@.transcript.len() == 0,
            r@.ch1 is None,
            r.cfg_view() == cfg@,
            r.tp_view() == local_tp@,
    {
        // our transport parameters into an exact buffer: made and zero-filled (`len + 1`), the caller's `Vec` freed
        // (1), then copied (`len`)
        let mut tp: CapVec<u8> = CapVec::new(local_tp.len());
        tp.push_slice(local_tp.as_slice());
        let tp = tp.into_vec();
        assert(tp@ =~= local_tp@);
        // each parser's buffers, zero-filled at creation (`mem_len` bytes plus one), then the small machines
        let p1 = ChParser::new(true);
        let p2 = ChParser::new(false);
        let r = ServerHandshake {
            cfg,
            local_tp: tp,
            phase: SpecPhase::Start,
            rd_i: Ghost(Seq::empty()),
            rd_h: Ghost(Seq::empty()),
            n_i: 0,
            n_h: 0,
            fr: Framer::new(),
            p1,
            p2,
            fin: FinTok::new(),
            hash: Sha256Stream::new(),
            tr: Ghost(Seq::empty()),
            ch1: Ghost(None),
            b1: Ghost(Seq::empty()),
            x1: Ghost(Seq::empty()),
            client_vd: [0u8; 32],
            err: 0,
        };
        proof {
            reveal(ServerHandshake::phase_ok);
            reveal(mach_f);
            assert(body_of(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
            assert(r.client_vd@ =~= zeros32());
        }
        r
    }

    /// One message's bytes from `data[i..]` through the machines, until the framer decides or the data ends; a
    /// ClientHello's bytes then go into the transcript stream. The readers are the caller's to update.
    /// The bytes from `data[start..]` through the machines until the message is decided or the data ends.
    #[verifier::spinoff_prover]
    fn feed_loop(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        start: usize,
        Ghost(r0): Ghost<Seq<u8>>,
    ) -> (j: usize)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            r0 == spec_reader(old(self)@, level),
            old(self).mach_ok(r0),
            !hs_decided(old(self).fr@, ty),
            old(self).fr@ == hs_run(hs_init(), r0, ty),
            old(self).phase is HrrSent ==> old(self).hrr_ok(),
            start < data@.len(),
            data@.len() <= MAX_TLS_FEED,
        ensures
            final(self).fixed_ok(),
            start < j <= data@.len(),
            final(self)@ == old(self)@,
            final(self).phase == old(self).phase,
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).b1 == old(self).b1,
            final(self).tr == old(self).tr,
            final(self).hash == old(self).hash,
            final(self).phase is Start ==> final(self).p2 == old(self).p2,
            final(self).phase is HrrSent ==> final(self).hrr_ok(),
            final(self).mem_len() == old(self).mem_len(),
            final(self).mach_ok(r0 + data@.subrange(start as int, j as int)),
            hs_decided(final(self).fr@, ty) ==> !hs_decided(
                hs_run(hs_init(), (r0 + data@.subrange(start as int, j as int)).drop_last(), ty),
                ty,
            ),
            j < data@.len() ==> hs_decided(final(self).fr@, ty),
    {
        let mut j = start;
        proof {
            assert(r0 + data@.subrange(start as int, start as int) =~= r0);
        }
        loop
            invariant_except_break
                j < data@.len(),
                !hs_decided(self.fr@, ty),
            invariant
                self.fixed_ok(),
                start <= j <= data@.len(),
                spec_expected(self.phase) == Some((level, ty)),
                self@ == old(self)@,
                self.n_i == old(self).n_i,
                self.n_h == old(self).n_h,
                self.cfg == old(self).cfg,
                self.local_tp == old(self).local_tp,
                self.b1 == old(self).b1,
                self.tr == old(self).tr,
                self.hash == old(self).hash,
                self.phase is Start ==> self.p2 == old(self).p2,
                self.phase is HrrSent ==> self.hrr_ok(),
                self.mem_len() == old(self).mem_len(),
                r0 == spec_reader(old(self)@, level),
                self.mach_ok(r0 + data@.subrange(start as int, j as int)),
                j > start && hs_decided(self.fr@, ty) ==> !hs_decided(
                    hs_run(hs_init(), (r0 + data@.subrange(start as int, j as int)).drop_last(), ty),
                    ty,
                ),
            ensures
                start < j <= data@.len(),
                j < data@.len() ==> hs_decided(self.fr@, ty),
            decreases data@.len() - j,
        {
            let ghost r = r0 + data@.subrange(start as int, j as int);
            proof {
            }
            let x = data[j];
            proof {
                self.lemma_mach_fr(r, level, ty);
            }
            let ghost fr0 = self.fr@;
            self.step_byte(level, ty, x, Ghost(r));
            j += 1;
            proof {
                assert(r0 + data@.subrange(start as int, j as int) =~= r.push(x));
                assert(r.push(x).drop_last() =~= r);
                self.lemma_mach_fr(r.push(x), level, ty);
                assert(hs_run(hs_init(), r.push(x).drop_last(), ty) == fr0);
            }
            if j == data.len() || self.fr.decided(ty) {
                break;
            }
        }
        j
    }

    fn feed(&mut self, level: Level, ty: u8, data: &[u8], i: usize) -> (j: usize)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(old(self).rd_i@, old(self).rd_h@, false),
            old(self)@.transcript.len() <= 0x1000,
            i < data@.len(),
            data@.len() <= MAX_TLS_FEED,
        ensures
            final(self).fixed_ok(),
            i < j <= data@.len(),
            final(self)@ == old(self)@,
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            ({
                let s2 = spec_with_reader(old(self)@, level, spec_reader(old(self)@, level) + data@.subrange(
                    i as int,
                    j as int,
                ));
                final(self).phase_ok(s2.initial, s2.handshake, hs_decided(final(self).fr@, ty))
            }),
            !hs_decided(final(self).fr@, ty) ==> j == data@.len(),
    {
        let ghost r0 = spec_reader(self@, level);
        let ghost o = *self;
        let start = i;
        proof {
            reveal(ServerHandshake::phase_ok);
            self.lemma_mach_fr(r0, level, ty);
        }
        let j = self.feed_loop(level, ty, data, i, Ghost(r0));
        let seg = slice_subrange(data, start, j);
        let ghost r1 = r0 + data@.subrange(start as int, j as int);
        assert(seg@ =~= data@.subrange(start as int, j as int));
        proof {
            self.lemma_mach_fr(r1, level, ty);
        }
        let ghost h0 = self.hash@;
        match self.phase {
            SpecPhase::Start | SpecPhase::HrrSent => {
                proof {
                    reveal(ServerHandshake::phase_ok);
                    reveal(ServerHandshake::hrr_ok);
                    o.lemma_mach_fr(r0, level, ty);
                    lemma_fr_open(r0, ty);
                }
                let _ = self.hash.absorb(seg);
            },
            _ => {},
        }
        proof {
            reveal(ServerHandshake::phase_ok);
            let s2 = spec_with_reader(old(self)@, level, r1);
            lemma_with_reader2(old(self)@, level, r0, r1);
            assert(r1.len() > 0);
            if self.phase is HrrSent {
                assert(self.hash@ == h0 + seg@);
                assert(h0 == self.tr@ + r0);
                assert((self.tr@ + r0) + seg@ =~= self.tr@ + r1);
            }
            if self.phase is Start {
                assert(self.hash@ == r0 + seg@);
            }
            assert(dec_ok(r1, ty, hs_decided(self.fr@, ty)));
            if self.phase is WaitFinished {
                assert(level is Handshake);
                assert(s2.handshake == r1);
            } else {
                assert(level is Initial);
                assert(s2.initial == r1);
                assert(s2.handshake == old(self)@.handshake);
            }
        }
        j
    }

}

impl<'a> ServerHandshake<'a> {
    /// The client Finished `m`: its verify_data against the one the flight computed.
    fn fin_done(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is WaitFinished,
            m.len() >= 4,
            old(self).fin@ == fin_run(fin_init(), m.skip(4)),
            old(evs).wf(),
            old(evs)@.len() < old(evs).cap(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es,
            },
    {
        proof {
            theorem_finished(m.skip(4));
        }
        let vd = match self.fin.result() {
            None => return Err(ALERT_DECODE_ERROR),
            Some(v) => v,
        };
        if !ct_eq32(&vd, &self.client_vd) {
            return Err(ALERT_DECRYPT_ERROR);
        }
        self.phase = SpecPhase::Complete;
        self.client_vd = [0u8; 32];
        assert(self.client_vd@ =~= zeros32());
        let ghost v0 = evs@;
        evs.push(TlsEvent::Complete);
        proof {
            lemma_evs_push(v0, TlsEvent::Complete);
        }
        Ok(())
    }
}

impl<'a> ServerHandshake<'a> {
    /// The flight for `ch` (the ClientHello whose body ends `t0`, the stream's bytes), from the parser's verdict `o`.
    /// A ClientHello's `Proceed` (`rfc_negotiate`'s choice): the flight.
    #[verifier::spinoff_prover]
    fn proceed_ch(
        &mut self,
        Ghost(ch): Ghost<SpecClientHello>,
        Ghost(body): Ghost<Seq<u8>>,
        Ghost(pv): Ghost<ChS>,
        h: bool,
        o: &ChOut,
        chain: usize,
        scheme: u16,
        share: usize,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start || old(self).phase is HrrSent,
            old(self).hash@.len() <= 0x2_0000,
            rfc_negotiate(ch, old(self).cfg@, h) == Ok::<Choice, u64>(Choice::Proceed { chain, scheme, share }),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(pv),
            ch_result(pv) == Ok::<SpecClientHello, u64>(ch),
            ch.key_shares matches Some(ks) ==> ch_ks_cnt(pv) == ks.len() && ch_ks_sec(pv) == scan_share(ks, 0),
            ch.key_shares is None ==> ch_ks_cnt(pv) == 0,
            ch_result(old(self).p1@) is Ok,
            ch_kept(old(self).p1@).transport_params == ch.transport_params,
            old(evs).wf(),
            old(evs)@.len() + 5 <= old(evs).cap(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_flight_err(old(self).cfg@, old(self).local_tp@, old(self).hash@, ch, chain as nat, scheme, share as nat, rand@, e),
            match spec_flight(
                old(self).cfg@,
                old(self).local_tp@,
                old(self).hash@,
                ch,
                chain as nat,
                scheme,
                share as nat,
                rand@,
            ) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok(f) => r is Ok && final(self)@ == SpecServerHs {
                    phase: SpecPhase::WaitFinished,
                    transcript: seq![],
                    ch1: None,
                    client_vd: f.client_vd,
                    ..old(self)@
                } && evs_view(final(evs)@) == evs_view(old(evs)@) + f.events && final(self).new_msg_ok(),
            },
    {
        proof {
            self.cfg.lemma_caps();
            reveal(rfc_negotiate);
            theorem_proceed_facts(ch, self.cfg@, h);
            lemma_ch_sid(body);
            assert(ch.legacy_session_id =~= Seq::<u8>::empty());
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        self.proceed(Ghost(ch), o, chain, scheme, share, rand, evs)
    }

    fn proceed(
        &mut self,
        Ghost(ch): Ghost<SpecClientHello>,
        o: &ChOut,
        chain: usize,
        scheme: u16,
        share: usize,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start || old(self).phase is HrrSent,
            old(self).hash@.len() <= 0x2_0000,
            flight_ch_ok(old(self).cfg@, ch, chain as nat, scheme, share as nat),
            o.share_ok ==> o.share@ == ch_peer(ch, share as nat),
            !o.share_ok ==> ch_peer(ch, share as nat).len() != 65,
            ch_result(old(self).p1@) is Ok,
            ch_kept(old(self).p1@).transport_params == ch.transport_params,
            old(evs).wf(),
            old(evs)@.len() + 5 <= old(evs).cap(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_flight_err(old(self).cfg@, old(self).local_tp@, old(self).hash@, ch, chain as nat, scheme, share as nat, rand@, e),
            match spec_flight(
                old(self).cfg@,
                old(self).local_tp@,
                old(self).hash@,
                ch,
                chain as nat,
                scheme,
                share as nat,
                rand@,
            ) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok(f) => r is Ok && final(self)@ == SpecServerHs {
                    phase: SpecPhase::WaitFinished,
                    transcript: seq![],
                    ch1: None,
                    client_vd: f.client_vd,
                    ..old(self)@
                } && evs_view(final(evs)@) == evs_view(old(evs)@) + f.events && final(self).new_msg_ok(),
            },
    {
        let none: [u8; 0] = [];
        let peer: &[u8] = if o.share_ok {
            o.share.as_slice()
        } else {
            none.as_slice()
        };
        let peer_tp = self.p1.kept().tp();
        assert(MAX_HS_BODY == 0x1_0000) by (compute);
        let r = build_flight_s(
            self.cfg,
            self.local_tp.as_slice(),
            &mut self.hash,
            Ghost(ch),
            peer,
            peer_tp,
            chain,
            scheme,
            share,
            rand,
            evs,
        );
        match r {
            Err(e) => Err(e),
            Ok(vd) => {
                self.phase = SpecPhase::WaitFinished;
                self.client_vd = vd;
                self.tr = Ghost(Seq::empty());
                self.ch1 = Ghost(None);
                self.fr = Framer::new();
                self.fin = FinTok::new();
                proof {
                    reveal(ServerHandshake::new_msg_ok);
                    reveal(ServerHandshake::phase_ok);
                    reveal(mach_f);
                }
                Ok(())
            },
        }
    }

    /// CH1 refused by negotiation's Retry: the HelloRetryRequest, and the transcript restarted as
    /// message_hash(CH1) and the HelloRetryRequest (RFC 8446 §4.4.1).
    #[verifier::spinoff_prover]
    fn hrr(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        evs: &mut CapVec<TlsEvent>,
    )
        requires
            old(self).fixed_ok(),
            old(self).phase is Start,
            old(self).hash@ == m,
            m.len() >= 4,
            m.len() <= 4 + MAX_HS_BODY,
            old(self).p1@ == ch_run(old(self).tab(), ch_init(None), m.skip(4)),
            rfc_client_hello(m.skip(4)) == Ok::<SpecClientHello, u64>(ch),
            old(self).p2.fresh(),
            old(self).p2@ == ch_init(None),
            old(evs).wf(),
            old(evs)@.len() < old(evs).cap(),
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            ({
                let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                &&& final(self)@ == SpecServerHs {
                    phase: SpecPhase::HrrSent,
                    transcript: spec_message_hash(m) + hrr,
                    ch1: Some(ch),
                    ch1_exts: spec_ch_exts(m.skip(4)),
                    ..old(self)@
                }
                &&& evs_view(final(evs)@) == evs_view(old(evs)@) + seq![
                    SpecTlsEvent::Send { level: Level::Initial, data: hrr },
                ]
            }),
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            final(evs)@.len() == old(evs)@.len() + 1,
            final(self).fr@ == hs_init(),
            final(self).hrr_ok(),
            final(self).hash@ == final(self).tr@,
            final(self).p2@ == ch_init(Some(ch_kept(final(self).p1@))),
            final(self).p2.count() == 0,
            final(self).new_msg_ok(),
    {
        proof {
            lemma_ch_sid(m.skip(4));
            assert(ch.legacy_session_id =~= Seq::<u8>::empty());
            theorem_ch(self.tab(), m.skip(4));
        }
        let (hrr, h2) = hrr_msgs(&self.hash, Ghost(m));
        self.hash = h2;
        self.tr = Ghost(spec_message_hash(m) + hrr@);
        self.ch1 = Ghost(Some(ch));
        self.b1 = Ghost(m.skip(4));
        self.x1 = Ghost(spec_ch_exts(m.skip(4)));
        self.phase = SpecPhase::HrrSent;
        self.p2.arm(Ghost(ch_kept(self.p1@)));
        self.fr = Framer::new();
        let ghost v0 = evs@;
        let e = TlsEvent::Send { level: Level::Initial, data: hrr.into_vec() };
        let ghost eg = e;
        evs.push(e);
        proof {
            lemma_evs_push(v0, eg);
            self.lemma_hrr_new();
        }
    }
}

impl<'a> ServerHandshake<'a> {
    /// Negotiation from the parser's summaries `o` of the ClientHello `ch` (`body`, run from `ch1`'s kept view into
    /// `pv`), with the facts about `pv` the flight needs (split out of `ch1_nego` and `ch2_nego` for rlimit).
    #[verifier::spinoff_prover]
    fn nego(
        &self,
        h: bool,
        Ghost(pv): Ghost<ChS>,
        Ghost(ch1): Ghost<Option<ChKeptView>>,
        Ghost(body): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        o: &ChOut,
    ) -> (r: Result<Choice, u64>)
        requires
            self.fixed_ok(),
            pv == ch_run(self.tab(), ch_init(ch1), body),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(pv),
        ensures
            r matches Ok(c) ==> rfc_negotiate(ch, self.cfg@, h) == Ok::<Choice, u64>(c),
            r matches Err(e) ==> allowed_negotiate_err(ch, self.cfg@, h, e),
            ch_result(pv) == Ok::<SpecClientHello, u64>(ch),
            ch.key_shares matches Some(ks) ==> ch_ks_cnt(pv) == ks.len() && ch_ks_sec(pv) == scan_share(ks, 0),
            ch.key_shares is None ==> ch_ks_cnt(pv) == 0,
            ch1 is None ==> ch_kept(pv).transport_params == ch.transport_params,
    {
        hide(rfc_negotiate);
        hide(rfc_client_hello);
        proof {
            self.lemma_ch_sums(pv, ch1, body, ch, o);
        }
        let r = negotiate_ch(self.cfg, h, o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt, o.ks_sec,
            Ghost(ch));
        r
    }

    /// The ClientHello `m` in phase Start: the parser's verdict, negotiation, then the HelloRetryRequest or the flight.
    #[verifier::spinoff_prover]
    fn ch1_done(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start,
            old(self).hash@ == m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            old(self).p1@ == ch_run(old(self).tab(), ch_init(None), m.skip(4)),
            old(self).p2.fresh(),
            old(self).p2@ == ch_init(None),
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() == 0,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
    {
        hide(rfc_negotiate);
        hide(spec_step);
        hide(rfc_client_hello);
        hide(spec_hello_retry_request_bytes);
        hide(spec_message_hash);
        let ghost tab = self.tab();
        let ghost body = m.skip(4);
        proof {
            theorem_ch_any(tab, None, body);
            lemma_step_ch1(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        proof {
            lemma_ch_run_ch1(tab, ch_init(None), body);
        }
        let o = self.p1.finish(None);
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        self.ch1_nego(Ghost(m), Ghost(ch), Ghost(body), &o, rand, evs)
    }

    /// CH1 parsed: negotiation, then the HelloRetryRequest or the flight.
    #[verifier::spinoff_prover]
    fn ch1_nego(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        Ghost(body): Ghost<Seq<u8>>,
        o: &ChOut,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is Start,
            old(self).hash@ == m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            old(self).p1@ == ch_run(old(self).tab(), ch_init(None), m.skip(4)),
            body == m.skip(4),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            o.ok(old(self).p1@),
            old(self).p2.fresh(),
            old(self).p2@ == ch_init(None),
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() == 0,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
    {
        hide(rfc_negotiate);
        hide(spec_step);
        hide(rfc_client_hello);
        hide(spec_hello_retry_request_bytes);
        hide(spec_message_hash);
        proof {
            lemma_step_ch1(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        proof {
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        let c = match self.nego(false, Ghost(self.p1@), Ghost(None), Ghost(body), Ghost(ch), o) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            Choice::Retry => {
                self.hrr(Ghost(m), Ghost(ch), evs);
                Ok(())
            },
            Choice::Proceed { chain, scheme, share } => self.proceed_ch(
                Ghost(ch),
                Ghost(body),
                Ghost(self.p1@),
                false,
                o,
                chain,
                scheme,
                share,
                rand,
                evs,
            ),
        }
    }

    /// ClientHello2 `m` (phase HrrSent): its verdict, the compare against CH1, negotiation, then the flight.
    #[verifier::spinoff_prover]
    fn ch2_done(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is HrrSent,
            old(self).hrr_ok(),
            old(self).hash@ == old(self).tr@ + m,
            4 <= m.len() <= 4 + MAX_HS_BODY,
            old(self).p2@ == ch_run(old(self).tab(), ch_init(Some(ch_kept(old(self).p1@))), m.skip(4)),
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() <= 1,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
    {
        hide(rfc_negotiate);
        hide(spec_step);
        hide(rfc_client_hello);
        hide(spec_hello_retry_request_bytes);
        hide(spec_message_hash);
        let ghost tab = self.tab();
        let ghost body = m.skip(4);
        let ghost b1 = self.b1@;
        proof {
            self.lemma_ch2_facts(m);
            lemma_step_ch2(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        proof {
            lemma_ch_run_ch1(tab, ch_init(Some(ch_kept(self.p1@))), body);
        }
        let o = self.p2.finish(Some(self.p1.kept()));
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        let ghost c1 = rfc_client_hello(b1)->Ok_0;
        if let Err(e) = ch2_check(o.cmp, Ghost(c1), Ghost(self@.ch1_exts), Ghost(ch), Ghost(spec_ch_exts(body))) {
            return Err(e);
        }
        proof {
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        self.ch2_nego(Ghost(m), Ghost(ch), Ghost(body), &o, rand, evs)
    }

    /// CH2, the same as CH1 but for its key shares: the negotiation and the flight.
    #[verifier::spinoff_prover]
    fn ch2_nego(
        &mut self,
        Ghost(m): Ghost<Seq<u8>>,
        Ghost(ch): Ghost<SpecClientHello>,
        Ghost(body): Ghost<Seq<u8>>,
        o: &ChOut,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            old(self).phase is HrrSent,
            old(self).hash@.len() <= 0x2_0000,
            body == m.skip(4),
            rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
            old(self)@.ch1 matches Some(c1) && spec_ch2_same(c1, old(self)@.ch1_exts, ch, spec_ch_exts(body)),
            old(self).hash@ == old(self)@.transcript + m,
            old(self).p2@ == ch_run(old(self).tab(), ch_init(Some(ch_kept(old(self).p1@))), body),
            o.ok(old(self).p2@),
            ch_result(old(self).p1@) is Ok,
            ch_kept(old(self).p1@).transport_params == ch.transport_params,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(evs)@.len() <= 1,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(self).rd_i == old(self).rd_i,
            final(self).rd_h == old(self).rd_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match ch2_out(old(self).cfg@, old(self).local_tp@, old(self)@, ch, old(self).hash@, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok(),
            },
    {
        hide(rfc_negotiate);
        hide(rfc_client_hello);
        reveal(ch2_out);
        proof {
            lemma_step_ch2(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        let ghost k1 = Some(ch_kept(self.p1@));
        let c = match self.nego(true, Ghost(self.p2@), Ghost(k1), Ghost(body), Ghost(ch), o) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            // unreachable (negotiate::theorem_no_second_hrr)
            Choice::Retry => Err(ALERT_ILLEGAL_PARAMETER),
            Choice::Proceed { chain, scheme, share } => self.proceed_ch(
                Ghost(ch),
                Ghost(body),
                Ghost(self.p2@),
                true,
                o,
                chain,
                scheme,
                share,
                rand,
                evs,
            ),
        }
    }

    /// The message `m` at `level`, decided by its last byte, stepped (`spec_step`).
    #[verifier::spinoff_prover]
    fn complete(
        &mut self,
        level: Level,
        ty: u8,
        Ghost(m): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).fixed_ok(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(
                if level is Initial { m } else { old(self).rd_i@ },
                if level is Handshake { m } else { old(self).rd_h@ },
                true,
            ),
            rfc_next_message(m, ty) == Ok::<Option<nat>, u64>(Some(m.len())),
            old(self)@.transcript.len() <= 0x1000,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            old(self).phase is Start ==> old(evs)@.len() == 0,
            old(self).phase is HrrSent ==> old(evs)@.len() <= 1,
            old(self).phase is WaitFinished ==> old(evs)@.len() == 0,
        ensures
            final(self).fixed_ok(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(self).n_i == old(self).n_i,
            final(self).n_h == old(self).n_h,
            final(evs).wf(),
            final(evs).cap() == old(evs).cap(),
            r matches Err(e) ==> allowed_step_err(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@, e),
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es
                    && final(self).new_msg_ok() && (final(self).phase is HrrSent ==> final(evs)@.len() <= 1),
            },
    {
        reveal(ServerHandshake::phase_ok);
        reveal(mach_f);
        proof {
            theorem_hs_frame(m, ty);
        }
        match self.phase {
            SpecPhase::WaitFinished => {
                let r = self.fin_done(Ghost(m), rand, evs);
                proof {
                    reveal(ServerHandshake::new_msg_ok);
                }
                r
            },
            SpecPhase::Start => self.ch1_done(Ghost(m), rand, evs),
            _ => self.ch2_done(Ghost(m), rand, evs),
        }
    }
}

impl<'a> ServerHandshake<'a> {
    /// Feeds CRYPTO data received at `level`; the events come back by move, in an exact buffer of `EV_CAP` slots, and
    /// only when the call succeeds (a failure is final: `Failed` repeats its first error). Exact: the outcome is
    /// `spec_on_crypto`'s.
    pub fn on_crypto_cv(
        &mut self,
        level: Level,
        data: &[u8],
        rand: &[u8; TLS_RAND_LEN],
    ) -> (r: (Result<(), u64>, CapVec<TlsEvent>))
        requires
            old(self).wf(),
            data@.len() <= MAX_TLS_FEED,
        ensures
            final(self).wf(),
            r.1.wf(),
            r.1@.len() <= EV_CAP,
            final(self).cfg_view() == old(self).cfg_view(),
            final(self).tp_view() == old(self).tp_view(),
            final(self).mem_len() == old(self).mem_len(),
            ({
                let (s2, res) = spec_on_crypto(
                    old(self).cfg_view(),
                    old(self).tp_view(),
                    old(self)@,
                    level,
                    data@,
                    rand@,
                );
                &&& final(self)@ == s2
                &&& res matches Err(e) ==> r.0 == Err::<(), u64>(e) && r.1@.len() == 0
                &&& res matches Ok(evs) ==> r.0 is Ok && evs_view(r.1@) == evs
            }),
            r.0 matches Err(e) ==> crate::api::allowed_tls_err(old(self).cfg_view(), old(self).tp_view(), old(self)@, level, data@, rand@, e),
    {
        hide(spec_step);
        reveal(ServerHandshake::phase_ok);
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost s0 = self@;
        proof {
            crate::api::lemma_tls_cost_values();
            theorem_reader_bound(cfg, tp, s0, level, data@, rand@);
        }
        let mut evs: CapVec<TlsEvent> = CapVec::new(EV_CAP);
        if let SpecPhase::Failed = self.phase {
            return (Err(self.err), evs);
        }
        let exp = expected(&self.phase);
        let ok_level = match exp {
            Some((l, _)) => same_level(l, level),
            None => false,
        };
        if data.len() > 0 && !ok_level {
            self.fail(ALERT_UNEXPECTED_MESSAGE);
            return (Err(ALERT_UNEXPECTED_MESSAGE), evs);
        }
        if data.len() == 0 {
            proof {
                lemma_with_reader2(s0, level, spec_reader(s0, level), spec_reader(s0, level));
                assert(spec_reader(s0, level) + data@ =~= spec_reader(s0, level));
                assert(spec_with_reader(s0, level, spec_reader(s0, level)) == s0);
                if ok_level {
                    let ty = exp->Some_0.1;
                    reveal(mach_f);
                    theorem_hs_frame(spec_reader(s0, level), ty);
                    lemma_drain_none(cfg, tp, s0, level, ty, rand@, seq![]);
                } else {
                    lemma_drain_off(cfg, tp, s0, level, rand@, seq![]);
                }
                assert(evs_view(evs@) =~= Seq::<SpecTlsEvent>::empty());
            }
            return (Ok(()), evs);
        }
        let ty = match exp {
            Some((_, t)) => t,
            None => {
                return (Ok(()), evs);
            },
        };
        let ghost target = spec_on_crypto(cfg, tp, s0, level, data@, rand@);
        let ghost rank0 = spec_rank(s0.phase);
        let ghost mut done: nat = 0;
        let mut i: usize = 0;
        proof {
            assert(data@.skip(0) =~= data@);
            assert(evs_view(evs@) =~= Seq::<SpecTlsEvent>::empty());
        }
        loop
            invariant
                self.fixed_ok(),
                self.n_i == self.rd_i@.len(),
                self.n_h == self.rd_h@.len(),
                self.cfg@ == cfg,
                self.local_tp@ == tp,
                self.cfg == old(self).cfg,
                self.local_tp == old(self).local_tp,
                self.mem_len() == old(self).mem_len(),
                cfg == old(self).cfg_view(),
                tp == old(self).tp_view(),
                target == spec_on_crypto(cfg, tp, s0, level, data@, rand@),
                s0 == old(self)@,
                spec_readers_ok(target.0),
                i < data@.len(),
                data@.len() <= MAX_TLS_FEED,
                spec_expected(self.phase) == Some((level, ty)),
                self.phase_ok(self.rd_i@, self.rd_h@, false),
                drain_from(cfg, tp, self@, level, data@, i as nat, rand@, evs_view(evs@)) == target,
                evs.wf(),
                evs.cap() == EV_CAP,
                evs_room(self.phase, evs@.len()),
                rank0 == spec_rank(s0.phase),
                done + spec_rank(self.phase) <= rank0,
                level is Initial ==> spec_rank(self.phase) >= 2 && rank0 <= 3,
                level is Handshake ==> rank0 == 1 && done == 0,
            decreases data@.len() - i,
        {
            proof {
            }
            match self.msg(level, ty, data, i, rand, &mut evs) {
                MsgOut::Failed(e) => {
                    proof {
                    }
                    return (Err(e), no_events());
                },
                MsgOut::Done => {
                    proof {
                        self.lemma_wf_back();
                        theorem_events_bound(cfg, tp, s0, level, data@, rand@);
                    }
                    return (Ok(()), evs);
                },
                MsgOut::Next(j) => {
                    proof {
                        done = done + 1;
                    }
                    i = j;
                },
            }
        }
    }

    /// One message, or the data's end: the bytes from `data[i..]` through the machines, then the message's step, or
    /// the leftover bytes into the reader.
    #[verifier::spinoff_prover]
    fn msg(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(old(self).rd_i@, old(self).rd_h@, false),
            i < data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            evs_room(old(self).phase, old(evs)@.len()),
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(evs).wf(),
            final(evs).cap() == EV_CAP,
            ({
                let d0 = drain_from(
                    old(self).cfg@,
                    old(self).local_tp@,
                    old(self)@,
                    level,
                    data@,
                    i as nat,
                    rand@,
                    evs_view(old(evs)@),
                );
                match r {
                    MsgOut::Failed(e) => d0 == (final(self)@, Err::<Seq<SpecTlsEvent>, u64>(e)) && final(self).wf(),
                    MsgOut::Done => d0 == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(evs_view(final(evs)@)))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(j) => {
                        &&& i < j < data@.len()
                        &&& d0 == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            j as nat,
                            rand@,
                            evs_view(final(evs)@),
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, final(evs)@.len())
                        &&& spec_rank(final(self).phase) < spec_rank(old(self).phase)
                    },
                }
            }),
    {
        hide(spec_step);
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost r0 = spec_reader(self@, level);
        proof {
            self.lemma_phase_facts(level, ty, r0, false);
            lemma_fr_open(r0, ty);
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        let j = self.feed(level, ty, data, i);
        let ghost r1 = r0 + data@.subrange(i as int, j as int);
        proof {
        }
        if !self.fr.decided(ty) {
            let n0 = match level {
                Level::Initial => self.n_i,
                _ => self.n_h,
            };
            let ghost o = *self;
            self.set_reader(level, Ghost(r1), n0 + (j - i));
            proof {
                self.lemma_phase_frame(&o, if level is Initial { r1 } else { o.rd_i@ }, if level is Handshake { r1 } else { o.rd_h@ }, false);
                self.lemma_phase_facts(level, ty, r1, false);
                assert(data@.skip(j as int) =~= Seq::<u8>::empty());
                assert(r1 + data@.skip(j as int) =~= r0 + data@.skip(i as int));
                lemma_with_reader2(o@, level, r1, r1);
                theorem_hs_frame(r1, ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand@, evs_view(evs@));
            }
            return MsgOut::Done;
        }
        let r = self.msg_dec(level, ty, data, i, j, Ghost(r1), rand, evs);
        proof {
        }
        r
    }

    /// The message decided by `data[j - 1]` (its bytes `r1`): the framer's verdict, then its step.
    #[verifier::spinoff_prover]
    fn msg_dec(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        j: usize,
        Ghost(r1): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(
                if level is Initial { r1 } else { old(self).rd_i@ },
                if level is Handshake { r1 } else { old(self).rd_h@ },
                true,
            ),
            hs_decided(old(self).fr@, ty),
            r1 == spec_reader(old(self)@, level) + data@.subrange(i as int, j as int),
            i < j <= data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            evs_room(old(self).phase, old(evs)@.len()),
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(evs).wf(),
            final(evs).cap() == EV_CAP,
            ({
                let d0 = drain_from(
                    old(self).cfg@,
                    old(self).local_tp@,
                    old(self)@,
                    level,
                    data@,
                    i as nat,
                    rand@,
                    evs_view(old(evs)@),
                );
                match r {
                    MsgOut::Failed(e) => d0 == (final(self)@, Err::<Seq<SpecTlsEvent>, u64>(e)) && final(self).wf(),
                    MsgOut::Done => d0 == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(evs_view(final(evs)@)))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(k) => {
                        &&& k == j && j < data@.len()
                        &&& d0 == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            k as nat,
                            rand@,
                            evs_view(final(evs)@),
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, final(evs)@.len())
                        &&& spec_rank(final(self).phase) < spec_rank(old(self).phase)
                    },
                }
            }),
    {
        proof {
            self.lemma_dec_msg(level, ty, r1);
        }
        match self.fr.read(ty) {
            Err(e) => {
                self.dec_fail(level, ty, data, i, j, Ghost(r1), e, Ghost(rand@), Ghost(evs_view(evs@)));
                MsgOut::Failed(e)
            },
            Ok(_) => self.step_msg(level, ty, data, i, j, Ghost(r1), rand, evs),
        }
    }

    /// The decided message `r1` (`data[i..j]` completes it) stepped; `data[j..]` becomes the reader.
    #[verifier::spinoff_prover]
    fn step_msg(
        &mut self,
        level: Level,
        ty: u8,
        data: &[u8],
        i: usize,
        j: usize,
        Ghost(r1): Ghost<Seq<u8>>,
        rand: &[u8; TLS_RAND_LEN],
        evs: &mut CapVec<TlsEvent>,
    ) -> (r: MsgOut)
        requires
            old(self).fixed_ok(),
            old(self).n_i == old(self).rd_i@.len(),
            old(self).n_h == old(self).rd_h@.len(),
            spec_expected(old(self).phase) == Some((level, ty)),
            old(self).phase_ok(
                if level is Initial { r1 } else { old(self).rd_i@ },
                if level is Handshake { r1 } else { old(self).rd_h@ },
                true,
            ),
            hs_decided(old(self).fr@, ty),
            rfc_next_message(r1, ty) == Ok::<Option<nat>, u64>(Some(r1.len())),
            old(self)@.transcript.len() <= 0x1000,
            level is Initial ==> old(self).rd_h@.len() == 0,
            r1 == spec_reader(old(self)@, level) + data@.subrange(i as int, j as int),
            i < j <= data@.len(),
            data@.len() <= MAX_TLS_FEED,
            old(evs).wf(),
            old(evs).cap() == EV_CAP,
            evs_room(old(self).phase, old(evs)@.len()),
        ensures
            final(self).fixed_ok(),
            final(self).n_i == final(self).rd_i@.len(),
            final(self).n_h == final(self).rd_h@.len(),
            final(self).cfg == old(self).cfg,
            final(self).local_tp == old(self).local_tp,
            final(self).mem_len() == old(self).mem_len(),
            final(evs).wf(),
            final(evs).cap() == EV_CAP,
            ({
                let d0 = drain_from(
                    old(self).cfg@,
                    old(self).local_tp@,
                    old(self)@,
                    level,
                    data@,
                    i as nat,
                    rand@,
                    evs_view(old(evs)@),
                );
                match r {
                    MsgOut::Failed(e) => d0 == (final(self)@, Err::<Seq<SpecTlsEvent>, u64>(e)) && final(self).wf(),
                    MsgOut::Done => d0 == (final(self)@, Ok::<Seq<SpecTlsEvent>, u64>(evs_view(final(evs)@)))
                        && final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false),
                    MsgOut::Next(k) => {
                        &&& k == j && j < data@.len()
                        &&& d0 == drain_from(
                            old(self).cfg@,
                            old(self).local_tp@,
                            final(self)@,
                            level,
                            data@,
                            k as nat,
                            rand@,
                            evs_view(final(evs)@),
                        )
                        &&& spec_expected(final(self).phase) == Some((level, ty))
                        &&& final(self).phase_ok(final(self).rd_i@, final(self).rd_h@, false)
                        &&& evs_room(final(self).phase, final(evs)@.len())
                        &&& spec_rank(final(self).phase) < spec_rank(old(self).phase)
                    },
                }
            }),
    {
        hide(spec_step);
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost rest = data@.skip(j as int);
        let ghost o = *self;
        proof {
            assert(r1 + rest =~= spec_reader(self@, level) + data@.skip(i as int));
            lemma_drain_msg(cfg, tp, self@, level, ty, rand@, evs_view(evs@), r1, rest);
        }
        self.set_reader(level, Ghost(rest), data.len() - j);
        proof {
            self.lemma_phase_frame(&o, if level is Initial { r1 } else { o.rd_i@ }, if level is Handshake { r1 } else { o.rd_h@ }, true);
            lemma_with_reader2(o@, level, r1, rest);
            lemma_step_facts(cfg, tp, self@, r1, rand@);
        }
        match self.complete(level, ty, Ghost(r1), rand, evs) {
            Err(e) => {
                self.fail(e);
                return MsgOut::Failed(e);
            },
            Ok(()) => {},
        }
        self.msg_next(level, ty, data, j, Ghost(rand@), Ghost(evs_view(evs@)), Ghost(evs@.len()))
    }
}

// ---- twin end

impl<'a> crate::api::TlsApi<'a> for ServerHandshake<'a> {
    open spec fn view(&self) -> crate::api_spec::SpecTls {
        crate::api_spec::SpecTls { hs: View::view(self), cfg: self.cfg_view(), tp: self.tp_view() }
    }

    open spec fn wf(&self) -> bool {
        ServerHandshake::wf(self)
    }

    open spec fn mem_len(&self) -> nat {
        ServerHandshake::mem_len(self)
    }

    proof fn lemma_wf(&self) {
        ServerHandshake::lemma_wf(self);
        crate::api::lemma_mem_tls_parts();
    }

    fn new(cfg: &'a ServerConfig, local_tp: Vec<u8>, Tracked(b): Tracked<&mut Budget>) -> (r: Self) {
        proof {
            crate::api::lemma_tls_cost_values();
        }
        ServerHandshake::new_b(cfg, local_tp, Tracked(b))
    }

    fn on_crypto(
        &mut self,
        level: Level,
        data: &[u8],
        rand: &[u8; TLS_RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Result<(), u64>, CapVec<TlsEvent>))
        ensures
            r.0 matches Err(e) ==> crate::api::allowed_tls_err(
                old(self).cfg_view(),
                old(self).tp_view(),
                View::view(old(self)),
                level,
                data@,
                rand@,
                e,
            ),
    {
        proof {
            self.cfg.lemma_caps();
            assert forall|i: int| 0 <= i < self.cfg@.len() implies chain_wf(#[trigger] self.cfg@[i]) && chain_capped(
                self.cfg@[i].der,
            ) by {}
            crate::send_bound::theorem_send_bound(self.cfg@, self.local_tp@, View::view(self), level, data@, rand@);
            crate::send_bound::theorem_params_fit(self.cfg@, self.local_tp@, View::view(self), level, data@, rand@);
            crate::send_bound::theorem_send_pot(self.cfg@, self.local_tp@, View::view(self), level, data@, rand@);
            crate::rfc_scope::theorem_tls_err_in_scope(self.cfg@, self.local_tp@, View::view(self), level, data@, rand@);
        }
        let r = self.on_crypto_cv_b(level, data, rand, Tracked(b));
        proof {
            assert(crate::api::tls_events(r.1@) =~= crate::flight_s::evs_view(r.1@));
            assert(Seq::<SpecTlsEvent>::empty() + crate::api::tls_events(r.1@) =~= crate::api::tls_events(r.1@));
        }
        r
    }

    fn pending(&self, level: Level) -> (r: bool) {
        ServerHandshake::pending(self, level)
    }

    fn tp_held(&self) -> (r: Option<(&[u8], usize)>) {
        ServerHandshake::tp_held(self)
    }

    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>) {
        proof {
            crate::api::lemma_tls_cost_values();
        }
        tick(Tracked(b), 0x100);
    }
}

} // verus!

// The selftest vectors of ct_eq32, a CT root (tools/ct-driver/selftest.txt), against the compiled fn.
#[cfg(test)]
mod ct_eq32_test {
    #[test]
    fn ct_eq32() {
        let a: [u8; 32] = core::array::from_fn(|i| if i < 16 { (i * 0x11) as u8 } else { (31 - i) as u8 });
        let mut b = a;
        assert!(super::ct_eq32(&a, &b));
        b[31] ^= 1;
        assert!(!super::ct_eq32(&a, &b));
    }
}

// `mem_len`'s 0x1000 covers the struct, and the fields `ServerHandshake::mem_len` counts as owning no heap have no drop glue, so
// none holds an allocation (`cfg` is a borrow).
const _: () = assert!(core::mem::size_of::<ServerHandshake<'static>>() <= 0x1000);
const _: () = assert!(!core::mem::needs_drop::<SpecPhase>() && !core::mem::needs_drop::<Ghost<Seq<u8>>>()
    && !core::mem::needs_drop::<Framer>() && !core::mem::needs_drop::<FinTok>()
    && !core::mem::needs_drop::<Sha256Stream>() && !core::mem::needs_drop::<Ghost<Option<SpecClientHello>>>()
    && !core::mem::needs_drop::<Ghost<Seq<SpecExt>>>() && !core::mem::needs_drop::<[u8; 32]>()
    && !core::mem::needs_drop::<&'static ServerConfig>());

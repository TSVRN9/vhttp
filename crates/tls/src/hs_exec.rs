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

/// The events one call returns at most: a HelloRetryRequest and a five-event flight (`spec_call_shape`).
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
                &&& h && !spec_same_except_shares(s.ch1->Some_0, ch) ==> st == Err::<
                    (SpecServerHs, Seq<SpecTlsEvent>),
                    u64,
                >(ALERT_ILLEGAL_PARAMETER)
                &&& (!h || spec_same_except_shares(s.ch1->Some_0, ch)) ==> match rfc_negotiate(ch, cfg, h) {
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
    assert(spent + (C_STEP + 4) * (n - i) + x_step() + 0x100 <= 0x80 + (C_STEP + 4) * n + 2 * (x_step() + 0x100))
        by (nonlinear_arith)
        requires
            spent <= 0x80 + (C_STEP + 4) * i + done * (x_step() + 0x100),
            0 <= i < n,
            done <= 1,
    ;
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
proof fn lemma_ch_sid(body: Seq<u8>)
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
/// Constant-time style: every byte is read, no early exit (TRUSTED.md: the timing is unproven).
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

    /// The memory the handshake holds: the parsers' buffers, our transport parameters and a constant for the rest.
    pub closed spec fn mem_len(&self) -> nat {
        self.p1.mem_len() + self.p2.mem_len() + self.local_tp@.len() + 0x1000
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

    /// After a step, the machines start the next message over empty readers.
    proof fn lemma_new_msg_phase(&self)
        requires
            self.new_msg_ok(),
            !(self.phase is HrrSent) || self.rd_i@ == Seq::<u8>::empty(),
            (self.phase is HrrSent || self.phase is WaitFinished) ==> self.rd_h@ == Seq::<u8>::empty(),
        ensures
            self.phase_ok(self.rd_i@, self.rd_h@, false),
    {
        reveal(ServerHandshake::new_msg_ok);
        reveal(ServerHandshake::phase_ok);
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
}

// ---- twin-master begin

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
            r.cfg_view() == cfg@,
            r.tp_view() == local_tp@,
            old(b).n() - final(b).n() <= 0x3_1000,
    {
        // each parser's buffers, zero-filled at creation (`mem_len` bytes plus one), then the small machines
        tick(Tracked(b), 0x1_8001);
        let p1 = ChParser::new(true);
        tick(Tracked(b), 0x1_8001);
        let p2 = ChParser::new(false);
        tick(Tracked(b), 0x200);
        let r = ServerHandshake {
            cfg,
            local_tp,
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
        let mut j = i;
        proof {
            reveal(ServerHandshake::phase_ok);
            assert(r0 + data@.subrange(start as int, start as int) =~= r0);
            self.lemma_mach_fr(r0, level, ty);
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
            Err(e) => return Err(e),
            Ok(v) => v,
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
    ) -> (r: Result<(), u64>)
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
            r is Ok,
            ({
                let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                &&& final(self)@ == SpecServerHs {
                    phase: SpecPhase::HrrSent,
                    transcript: spec_message_hash(m) + hrr,
                    ch1: Some(ch),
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
        let hrr = ser_hrr_b(Tracked(b));
        let th = snap_b(&self.hash, Tracked(b));
        let mh = ser_36_b(HT_MESSAGE_HASH, &th, Tracked(b));
        assert(mh@ =~= spec_message_hash(m));
        tick(Tracked(b), 0x100);
        self.hash = Sha256Stream::new();
        let _ = self.hash.absorb_b(mh.as_slice(), Tracked(b));
        let _ = self.hash.absorb_b(hrr.as_slice(), Tracked(b));
        self.tr = Ghost(mh@ + hrr@);
        self.ch1 = Ghost(Some(ch));
        self.b1 = Ghost(m.skip(4));
        self.phase = SpecPhase::HrrSent;
        self.p2.arm(Ghost(ch_kept(self.p1@)));
        self.fr = Framer::new();
        let ghost v0 = evs@;
        let e = TlsEvent::Send { level: Level::Initial, data: hrr.into_vec() };
        let ghost eg = e;
        evs.push(e);
        proof {
            lemma_evs_push(v0, eg);
            lemma_hrr_bytes_len();
            reveal(ServerHandshake::hrr_ok);
            reveal(ServerHandshake::new_msg_ok);
            reveal(ServerHandshake::phase_ok);
            reveal(mach_f);
            assert(body_of(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
            assert(self.tr@ + Seq::<u8>::empty() =~= self.tr@);
        }
        Ok(())
    }
}

impl<'a> ServerHandshake<'a> {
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
            lemma_step_ch(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        let o = self.p1.finish();
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        proof {
            self.cfg.lemma_caps();
            theorem_ch_masks_any(tab, None, body);
            if ch.key_shares is None {
                lemma_no_ks(self.p1@);
            }
        }
        tick(Tracked(b), 16);
        let c = match negotiate_ch_b(self.cfg, false, o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt,
            o.ks_sec, Ghost(ch), Tracked(b)) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            Choice::Retry => self.hrr_b(Ghost(m), Ghost(ch), evs, Tracked(b)),
            Choice::Proceed { chain, scheme, share } => {
                proof {
                    reveal(rfc_negotiate);
                    theorem_proceed_facts(ch, self.cfg@, false);
                    lemma_ch_sid(body);
                    assert(ch.legacy_session_id =~= Seq::<u8>::empty());
                    assert(MAX_HS_BODY == 0x1_0000) by (compute);
                }
                self.proceed_b(Ghost(ch), &o, chain, scheme, share, rand, evs, Tracked(b))
            },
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
            reveal(ServerHandshake::hrr_ok);
            theorem_ch(tab, b1);
            theorem_ch_any(tab, Some(ch_kept(self.p1@)), body);
            lemma_step_ch(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        let o = self.p2.finish();
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        let ghost c1 = rfc_client_hello(b1)->Ok_0;
        proof {
            theorem_ch2(tab, b1, body);
        }
        if o.cmp {
            return Err(ALERT_ILLEGAL_PARAMETER);
        }
        proof {
            self.cfg.lemma_caps();
            theorem_ch_masks_any(tab, Some(ch_kept(self.p1@)), body);
            if ch.key_shares is None {
                lemma_no_ks(self.p2@);
            }
        }
        tick(Tracked(b), 16);
        let c = match negotiate_ch_b(self.cfg, true, o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt,
            o.ks_sec, Ghost(ch), Tracked(b)) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            // unreachable (negotiate::theorem_no_second_hrr)
            Choice::Retry => Err(ALERT_ILLEGAL_PARAMETER),
            Choice::Proceed { chain, scheme, share } => {
                proof {
                    reveal(rfc_negotiate);
                    theorem_proceed_facts(ch, self.cfg@, true);
                    lemma_ch_sid(body);
                    assert(ch.legacy_session_id =~= Seq::<u8>::empty());
                    assert(MAX_HS_BODY == 0x1_0000) by (compute);
                }
                self.proceed_b(Ghost(ch), &o, chain, scheme, share, rand, evs, Tracked(b))
            },
        }
    }

    /// The message `m` at `level`, decided by its last byte, stepped (`spec_step`).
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
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost r0 = spec_reader(self@, level);
        proof {
            reveal(ServerHandshake::phase_ok);
            reveal(ServerHandshake::hrr_ok);
            self.lemma_mach_fr(r0, level, ty);
            lemma_fr_open(r0, ty);
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        let j = self.feed_b(level, ty, data, i, Tracked(b));
        let ghost r1 = r0 + data@.subrange(i as int, j as int);
        let ghost rest = data@.skip(j as int);
        proof {
            assert(r1 + rest =~= r0 + data@.skip(i as int));
        }
        let n0 = match level {
            Level::Initial => self.n_i,
            _ => self.n_h,
        };
        if !self.fr.decided(ty) {
            self.set_reader(level, Ghost(r1), n0 + (j - i));
            proof {
                assert(rest =~= Seq::<u8>::empty());
                assert(r1 + rest =~= r1);
                lemma_with_reader2(self@, level, r1, r1);
                reveal(mach_f);
                theorem_hs_frame(r1, ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand@, evs_view(evs@));
            }
            return MsgOut::Done;
        }
        match self.fr.read(ty) {
            Err(e) => {
                proof {
                    reveal(mach_f);
                    lemma_fr_close(r1.drop_last(), r1.last(), ty);
                    assert(r1.drop_last().push(r1.last()) =~= r1);
                    lemma_drain_err(cfg, tp, self@, level, ty, rand@, evs_view(evs@), r1, rest, e);
                }
                self.set_reader(level, Ghost(r1 + rest), n0 + (data.len() - i));
                self.fail(e);
                return MsgOut::Failed(e);
            },
            Ok(_) => {},
        }
        proof {
            reveal(mach_f);
            lemma_fr_close(r1.drop_last(), r1.last(), ty);
            assert(r1.drop_last().push(r1.last()) =~= r1);
            lemma_drain_msg(cfg, tp, self@, level, ty, rand@, evs_view(evs@), r1, rest);
            lemma_step_facts(cfg, tp, spec_with_reader(self@, level, rest), r1, rand@);
        }
        self.set_reader(level, Ghost(rest), data.len() - j);
        match self.complete_b(level, ty, Ghost(r1), rand, evs, Tracked(b)) {
            Err(e) => {
                self.fail(e);
                return MsgOut::Failed(e);
            },
            Ok(()) => {},
        }
        let still = match expected(&self.phase) {
            Some((l, _)) => same_level(l, level),
            None => false,
        };
        proof {
            reveal(ServerHandshake::phase_ok);
            if !(level is Handshake) {
                assert(self.rd_h@ =~= Seq::<u8>::empty());
            }
        }
        if !still {
            proof {
                assert(rest + data@.skip(data@.len() as int) =~= rest);
                lemma_with_reader2(self@, level, rest, rest);
                lemma_drain_off(cfg, tp, self@, level, rand@, evs_view(evs@));
                self.lemma_new_msg_phase();
            }
            return MsgOut::Done;
        }
        self.set_reader(level, Ghost(Seq::empty()), 0);
        proof {
            assert(Seq::<u8>::empty() + rest =~= rest);
            lemma_with_reader2(self@, level, Seq::empty(), rest);
            self.lemma_new_msg_phase();
        }
        if j == data.len() {
            proof {
                lemma_with_reader2(self@, level, Seq::empty(), Seq::empty());
                reveal(mach_f);
                theorem_hs_frame(Seq::empty(), ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand@, evs_view(evs@));
            }
            return MsgOut::Done;
        }
        MsgOut::Next(j)
    }
}

// ---- twin-master end

// ---- twin begin (generated by tools/tls_twin.py from the master above; do not edit)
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
        // each parser's buffers, zero-filled at creation (`mem_len` bytes plus one), then the small machines
        let p1 = ChParser::new(true);
        let p2 = ChParser::new(false);
        let r = ServerHandshake {
            cfg,
            local_tp,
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
        let mut j = i;
        proof {
            reveal(ServerHandshake::phase_ok);
            assert(r0 + data@.subrange(start as int, start as int) =~= r0);
            self.lemma_mach_fr(r0, level, ty);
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
            match spec_step(old(self).cfg@, old(self).local_tp@, old(self)@, m, rand@) {
                Err(e) => r == Err::<(), u64>(e) && final(self)@ == old(self)@ && final(evs)@ == old(evs)@,
                Ok((s2, es)) => r is Ok && final(self)@ == s2 && evs_view(final(evs)@) == evs_view(old(evs)@) + es,
            },
    {
        proof {
            theorem_finished(m.skip(4));
        }
        let vd = match self.fin.result() {
            Err(e) => return Err(e),
            Ok(v) => v,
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
    ) -> (r: Result<(), u64>)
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
            r is Ok,
            ({
                let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                &&& final(self)@ == SpecServerHs {
                    phase: SpecPhase::HrrSent,
                    transcript: spec_message_hash(m) + hrr,
                    ch1: Some(ch),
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
        let hrr = ser_hrr();
        let th = snap(&self.hash);
        let mh = ser_36(HT_MESSAGE_HASH, &th);
        assert(mh@ =~= spec_message_hash(m));
        self.hash = Sha256Stream::new();
        let _ = self.hash.absorb(mh.as_slice());
        let _ = self.hash.absorb(hrr.as_slice());
        self.tr = Ghost(mh@ + hrr@);
        self.ch1 = Ghost(Some(ch));
        self.b1 = Ghost(m.skip(4));
        self.phase = SpecPhase::HrrSent;
        self.p2.arm(Ghost(ch_kept(self.p1@)));
        self.fr = Framer::new();
        let ghost v0 = evs@;
        let e = TlsEvent::Send { level: Level::Initial, data: hrr.into_vec() };
        let ghost eg = e;
        evs.push(e);
        proof {
            lemma_evs_push(v0, eg);
            lemma_hrr_bytes_len();
            reveal(ServerHandshake::hrr_ok);
            reveal(ServerHandshake::new_msg_ok);
            reveal(ServerHandshake::phase_ok);
            reveal(mach_f);
            assert(body_of(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
            assert(self.tr@ + Seq::<u8>::empty() =~= self.tr@);
        }
        Ok(())
    }
}

impl<'a> ServerHandshake<'a> {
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
            lemma_step_ch(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        let o = self.p1.finish();
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        proof {
            self.cfg.lemma_caps();
            theorem_ch_masks_any(tab, None, body);
            if ch.key_shares is None {
                lemma_no_ks(self.p1@);
            }
        }
        let c = match negotiate_ch(self.cfg, false, o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt,
            o.ks_sec, Ghost(ch)) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            Choice::Retry => self.hrr(Ghost(m), Ghost(ch), evs),
            Choice::Proceed { chain, scheme, share } => {
                proof {
                    reveal(rfc_negotiate);
                    theorem_proceed_facts(ch, self.cfg@, false);
                    lemma_ch_sid(body);
                    assert(ch.legacy_session_id =~= Seq::<u8>::empty());
                    assert(MAX_HS_BODY == 0x1_0000) by (compute);
                }
                self.proceed(Ghost(ch), &o, chain, scheme, share, rand, evs)
            },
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
            reveal(ServerHandshake::hrr_ok);
            theorem_ch(tab, b1);
            theorem_ch_any(tab, Some(ch_kept(self.p1@)), body);
            lemma_step_ch(self.cfg@, self.local_tp@, self@, m, rand@);
        }
        let o = self.p2.finish();
        if let Some(e) = o.alert {
            return Err(e);
        }
        let ghost ch = rfc_client_hello(body)->Ok_0;
        let ghost c1 = rfc_client_hello(b1)->Ok_0;
        proof {
            theorem_ch2(tab, b1, body);
        }
        if o.cmp {
            return Err(ALERT_ILLEGAL_PARAMETER);
        }
        proof {
            self.cfg.lemma_caps();
            theorem_ch_masks_any(tab, Some(ch_kept(self.p1@)), body);
            if ch.key_shares is None {
                lemma_no_ks(self.p2@);
            }
        }
        let c = match negotiate_ch(self.cfg, true, o.aes, o.h3, o.p256, o.sa_mask, o.sc_some, o.sc_mask, o.ks_cnt,
            o.ks_sec, Ghost(ch)) {
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        match c {
            // unreachable (negotiate::theorem_no_second_hrr)
            Choice::Retry => Err(ALERT_ILLEGAL_PARAMETER),
            Choice::Proceed { chain, scheme, share } => {
                proof {
                    reveal(rfc_negotiate);
                    theorem_proceed_facts(ch, self.cfg@, true);
                    lemma_ch_sid(body);
                    assert(ch.legacy_session_id =~= Seq::<u8>::empty());
                    assert(MAX_HS_BODY == 0x1_0000) by (compute);
                }
                self.proceed(Ghost(ch), &o, chain, scheme, share, rand, evs)
            },
        }
    }

    /// The message `m` at `level`, decided by its last byte, stepped (`spec_step`).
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
        let ghost cfg = self.cfg@;
        let ghost tp = self.local_tp@;
        let ghost r0 = spec_reader(self@, level);
        proof {
            reveal(ServerHandshake::phase_ok);
            reveal(ServerHandshake::hrr_ok);
            self.lemma_mach_fr(r0, level, ty);
            lemma_fr_open(r0, ty);
            assert(MAX_HS_BODY == 0x1_0000) by (compute);
        }
        let j = self.feed(level, ty, data, i);
        let ghost r1 = r0 + data@.subrange(i as int, j as int);
        let ghost rest = data@.skip(j as int);
        proof {
            assert(r1 + rest =~= r0 + data@.skip(i as int));
        }
        let n0 = match level {
            Level::Initial => self.n_i,
            _ => self.n_h,
        };
        if !self.fr.decided(ty) {
            self.set_reader(level, Ghost(r1), n0 + (j - i));
            proof {
                assert(rest =~= Seq::<u8>::empty());
                assert(r1 + rest =~= r1);
                lemma_with_reader2(self@, level, r1, r1);
                reveal(mach_f);
                theorem_hs_frame(r1, ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand@, evs_view(evs@));
            }
            return MsgOut::Done;
        }
        match self.fr.read(ty) {
            Err(e) => {
                proof {
                    reveal(mach_f);
                    lemma_fr_close(r1.drop_last(), r1.last(), ty);
                    assert(r1.drop_last().push(r1.last()) =~= r1);
                    lemma_drain_err(cfg, tp, self@, level, ty, rand@, evs_view(evs@), r1, rest, e);
                }
                self.set_reader(level, Ghost(r1 + rest), n0 + (data.len() - i));
                self.fail(e);
                return MsgOut::Failed(e);
            },
            Ok(_) => {},
        }
        proof {
            reveal(mach_f);
            lemma_fr_close(r1.drop_last(), r1.last(), ty);
            assert(r1.drop_last().push(r1.last()) =~= r1);
            lemma_drain_msg(cfg, tp, self@, level, ty, rand@, evs_view(evs@), r1, rest);
            lemma_step_facts(cfg, tp, spec_with_reader(self@, level, rest), r1, rand@);
        }
        self.set_reader(level, Ghost(rest), data.len() - j);
        match self.complete(level, ty, Ghost(r1), rand, evs) {
            Err(e) => {
                self.fail(e);
                return MsgOut::Failed(e);
            },
            Ok(()) => {},
        }
        let still = match expected(&self.phase) {
            Some((l, _)) => same_level(l, level),
            None => false,
        };
        proof {
            reveal(ServerHandshake::phase_ok);
            if !(level is Handshake) {
                assert(self.rd_h@ =~= Seq::<u8>::empty());
            }
        }
        if !still {
            proof {
                assert(rest + data@.skip(data@.len() as int) =~= rest);
                lemma_with_reader2(self@, level, rest, rest);
                lemma_drain_off(cfg, tp, self@, level, rand@, evs_view(evs@));
                self.lemma_new_msg_phase();
            }
            return MsgOut::Done;
        }
        self.set_reader(level, Ghost(Seq::empty()), 0);
        proof {
            assert(Seq::<u8>::empty() + rest =~= rest);
            lemma_with_reader2(self@, level, Seq::empty(), rest);
            self.lemma_new_msg_phase();
        }
        if j == data.len() {
            proof {
                lemma_with_reader2(self@, level, Seq::empty(), Seq::empty());
                reveal(mach_f);
                theorem_hs_frame(Seq::empty(), ty);
                lemma_drain_none(cfg, tp, self@, level, ty, rand@, evs_view(evs@));
            }
            return MsgOut::Done;
        }
        MsgOut::Next(j)
    }
}

// ---- twin end

impl<'a> ServerHandshake<'a> {
    /// Feeds CRYPTO data received at `level` (quictls's budget-less glue, until it converts): `on_crypto_cv`'s events
    /// appended to `ev` when the call succeeds; a failure is final (`Failed` returns its first error from then on).
    pub fn on_crypto(
        &mut self,
        level: Level,
        data: &[u8],
        rand: &[u8; TLS_RAND_LEN],
        ev: &mut Vec<TlsEvent>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            data@.len() <= MAX_TLS_FEED,
        ensures
            final(self).wf(),
            final(self).cfg_view() == old(self).cfg_view(),
            final(self).tp_view() == old(self).tp_view(),
            ({
                let (s2, res) = spec_on_crypto(
                    old(self).cfg_view(),
                    old(self).tp_view(),
                    old(self)@,
                    level,
                    data@,
                    rand@,
                );
                &&& res matches Err(e) ==> r == Err::<(), u64>(e) && final(self)@ == s2 && final(ev)@
                    == old(ev)@
                &&& res matches Ok(evs) ==> (r is Ok && final(self)@ == s2 && final(ev).deep_view()
                    == old(ev).deep_view() + evs) || (r == Err::<(), u64>(ALERT_INTERNAL_ERROR)
                    && final(self)@ == spec_failed(s2, ALERT_INTERNAL_ERROR) && final(ev)@ == old(ev)@)
            }),
            r matches Err(e) ==> crate::api::allowed_tls_err(
                old(self).cfg_view(),
                old(self).tp_view(),
                old(self)@,
                level,
                data@,
                rand@,
                e,
            ),
    {
        let (r, mut evs) = self.on_crypto_cv(level, data, rand);
        if r.is_err() {
            return r;
        }
        let ghost v0 = evs@;
        let ghost e0 = ev.deep_view();
        let n = evs.len();
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n,
                n == v0.len(),
                evs.wf(),
                evs@.len() == n,
                forall|q: int| k <= q < n ==> evs@[q] == v0[q],
                ev.deep_view() == e0 + evs_view(v0.take(k as int)),
                ev@.len() == old(ev)@.len() + k,
            decreases n - k,
        {
            let e = evs.replace(k, TlsEvent::Complete);
            let ghost eg = e;
            let ghost dv0 = ev.deep_view();
            ev.push(e);
            proof {
                assert(ev.deep_view() =~= dv0.push(eg.deep_view()));
                assert(v0.take(k + 1) =~= v0.take(k as int).push(eg));
                lemma_evs_push(v0.take(k as int), eg);
                assert(ev.deep_view() =~= e0 + evs_view(v0.take(k + 1)));
            }
            k += 1;
        }
        assert(v0.take(n as int) =~= v0);
        r
    }
}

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
        crate::api::lemma_tls_cost_values();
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
    ) -> (r: (Result<(), u64>, CapVec<TlsEvent>)) {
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
}

} // verus!
